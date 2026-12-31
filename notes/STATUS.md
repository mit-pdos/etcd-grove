# Status (Lean port)

The verified server pins etcd `edc800c6f262` (`d7c7f6434abc` with `errors.As` moved to `errors.AsType`, #29). Four Go regression cases
send an image at index 7 after recovery with HardState commit 3. They cover
current and legacy backends, with and without the bootstrap configuration.
Another test starts from the same MemoryStorage passed to RestartNode and
checks empty storage, a compacted base, and entries spanning three terms.
Lean checks the send using either metadata source and the clearing of the
cached configuration when an incoming snapshot replaces the backend.
The VM checked the linked server, from both node constructors through the Ready
worker and both apply paths. A Ready preserves the term at a pending backend
index when a later batch replaces the log suffix. The apply worker uses that
term to send the frozen image. The restart theorem covers graceful recovery.
The Go regression exercises a recovered commit below the backend index.
The replay repair landed at `2c47b4340a9b`. The VM built all 22,932 jobs.
The global trust check matched 502 axioms and zero sorries. All 51
collections matched, including the MVCC workload after sharing the metadata readers. [Snapshot proof and regression](snapguard-removal-plan.md).

**Last updated:** 2026-12-31 (**Build performance: QuePaxa's two `ProposerMessage` `PbModelAppend` proofs, 116s and 76s, now take 18s and 13s** (`perf/2026-12-31`, #74): each optional field's `if` is joined (`wp_join`) at the bytes so far, so the rest of the function is proved once, not once per combination of fields. 117 more modules split field after field without joining (887s of CPU). Statements and fingerprints unchanged: "Build performance (2026-12-31)"); 2026-12-30 (**Build performance: epaxos `Replica.handlePrepareReply` 39.5s -> 29.1s** (`perf/2026-12-30`, #74), its record splits trying `trivial` last; a sweep of the 55 slowest idle proof modules for failed tactic search found little else (24s in `storage.newBackend`, under 3s elsewhere). Statements and fingerprints unchanged: "Build performance (2026-12-30)"); 2026-12-29 (**Build performance: the two slowest modules of the build, 206s and 143s, now take 7.5s and 4.2s** (`perf/2026-12-29`, #74). `loggableValueCompare`'s and `loggablePutRequest`'s `PbModelCompactText` proofs ran each field's loop on the `wp_join`'s continuation too, where it stepped through the rest of the function and failed; a `fail_if_success iclear HΦ` guard keeps it to the branches. Statements and fingerprints unchanged: "Build performance (2026-12-29)"); 2026-12-28 (**klog's `Errorf` and `Warningf` are proved over their translated bodies** (`zp3-ax-klogerr/2026-12-28`), specs unchanged but for a `[]string` argument, now owned whole. Their two axioms are gone, with what they claimed of the arguments. Two smaller ones take their place (`Proof/k8s_io/klog/v2/ImplOk.lean`): `loggingT.output` returns, writing to standard error, and `buffer.Buffer.FormatHeader` appends a header. `klogInit` gains the seven settings and variables the two functions read. klog bug found: `issues/klog-printf-empty-message-panic.md`); 2026-12-28 (**#102 item 10 on lean `22852b15398`: the server side of `Downgrade` and the downgrade workload** (`p2-dgwlc-port/2026-12-23`, merged with lean through its parents `p2-dgver-port`, `p2-dgver-port-semver` and `p2-vermon2-port`, whose work lean already had from `a9fe17fbf73`: their merges take lean's tree). `Workload.downgrade` is kind 18, the slot lean kept for it, so every kind 0 to 23 is named; `withMaint` may add it to every class but the auth ones (the Locks and Quota classes too), `NoMaint` excludes 11, 14, 17, 18 and 23, and a well-formed deployment has at most 19 workloads. The Maintenance table's `Status` holds no downgrade enabled and serves `Downgrade` (`etcdhttp.verSrvOk` through `servesOff_maintenanceOn`). Not landed: waits for the review of #102 item 10); 2026-12-28 (**Member peer URL updates** (`codex1-memberready102/2026-12-28`, #102). `api/membership/UpdateRaftAttributesLinked.lean` proves `RaftCluster.UpdateRaftAttributes` for a per-ID URL policy. It ignores a missing member, replaces only the URLs of an existing member even during replay, and saves on a fresh V3 apply. The schema proof preserves the incoming slice for the caller’s subsequent transport read. The fixed directory specializes the policy to equality. The `Allowed` variants in `ReadinessLinked` use the same lock for voter snapshots and all three readiness decisions. Library result only. Connecting `ConfChangeUpdateNode` to apply and proving `Transport.UpdatePeer` remain open.); 2026-12-28 (**Membership readiness checks proved as library methods** (`codex1-memberready102/2026-12-28`, #102). `api/membership/ReadinessLinked.lean` links `Member.IsStarted`, `RaftCluster.VotingMembers` and the three `IsReadyTo*` methods. The `At` variants take a caller observation of the exact map under the cluster lock. The `Read` variants need only persistent resources, so concurrent RPCs can call them without the apply thread’s `clusterMem`. Callers that own `clusterMem` recover it and identify the snapshot with their map. The snapshot contains the sorted non-learners and each decision matches the prospective quorum test. Addition also accepts a single started voter for recovery. Promotion counts the candidate as started without checking its ID. The deployment is unchanged. All 13 linked results use only Lean’s standard axioms. The two fingerprints of `membership.RaftCluster.String.implOk` and `v3rpc.logUnaryRequestStats.implOk` change through the generated method tables. They require review before landing.); 2026-12-28 (**klog's `Verbose.Infof`, `Verbose.InfoS` and `Background` are proved over their translated bodies**, three axioms and `opaque` bodies gone (`zp3-ax-klog/2026-12-28`). The first two are proved for a disabled `Verbose`: klog's init fact, `klogInit`, now says its verbosity is 0, which holds of the verified programs and not of one run with `-v` (`notes/axiom-review/klog-verbosity.md`). `klogLogger` and logr's `runtimeInfo` are translated, their initializers run. klog's own `init` (`klog.go:426`: the settings and fifteen flags) is translated too and proved (`Spec/k8s_io/klog/v2/init__0.lean`), in place of a trusted model that did nothing (`zp3-ax-kloginit/2026-12-28`)); 2026-12-28 (**`grpc.WithKeepaliveParams` is proved over its translated body**, its axiom gone, its spec unchanged (`zp3-ax-snap/2026-12-28`). grpc `internal`'s package fact now also keeps `KeepaliveMinPingTime` at ten seconds, which its initializer proof establishes); 2026-12-28 (**`io.Pipe`, `io.PipeWriter.CloseWithError`, `io.MultiReader` and `snap.NewMessage` are no longer axioms; `CloseWithError`'s was false** (`zp3-ax-snap/2026-12-28`): closing a pipe with `io.EOF` ends the stream as a clean close does, and the axiom let a reader take any `io.EOF` for a complete snapshot (`notes/axiom-review/pipe-close-eof.md`, with the contradiction in Lean and a Go test). etcd has no bug there: `exactReadCloser` turns an early end into `ErrShortRead`. It and `NewMessage` are translated and proved, over the measured pipe (`io.PipeExact`); `backend.readerStreams` is a definition. The etcd pin is `a8f0b4b4eb9` (upamanyus/etcd#4: the reader's byte count is atomic, since `Close` may run during a `Read`)); 2026-12-28 (**The six `reflect` axioms of the k8s store's list path are theorems** (`zp3-ax-reflect/2026-12-28`, pin Perennial `8054856292e`, perennial#792): `New`, `Zero`, `Value.Set`, `MakeSlice`, `Append` and `Copy`, over Perennial's translated bodies. The opaque `reflZero` and `reflSliceV` go: a `Value` holds its slice or zero value by Perennial's `Value.holds`. `Value.Set` has no spec yet at an interface type. The old `Append` axiom had no premise on the length and was still true: `notes/axiom-review/reflect-append.md`)
This file is where the port is now: a summary checked against the repository, then the
sections that still describe the current design or state, by area. Its history -- the
sections of states since superseded, stage-by-stage logs of finished tracks, the full "Last
updated" list -- is `notes/status-history.md` (append-only). When a section here is superseded,
move it there whole and leave a pointer; the index at the end of this file lists every heading
that moved, so a reference `notes/STATUS.md, "..."` to one of them resolves there. The design
record is `notes/decisions.md`; the Rocq development's notes are on branch `main`
(`git show main:notes/STATUS.md`).

## Wire trees that leave fields out: the repair (2026-12-22, #102, open)

`etc/pbtree-known.txt` lists 18 rows, nine tree definitions, whose wire tree lacks a field of its Go struct. No axiom was
found false for it (`notes/axiom-review/wire-trees-trace.md`), but the trees cannot carry a law of exact decoding. One later
branch repairs them all, and empties the list:
- complete reply trees, with the `Header`, for the five empty admin replies (`emptyRepTree`) and `authenticateRepTree`;
- `HashedPassword` in `userAddReqTree`, `NoPassword` in `userOptsTree`;
- the union in v3rpc's `watchReqTree` (its case `.other`);
- the oneofs of `EtcdPb`'s `cmpTree`, `reqOpTree`, `respOpTree` and `watchReqTree` (`VTree` has no node for a conversion to
  an interface).

## `Serve_dist` proved (2026-12-19, #98)

`etcd_dist.Serve_dist.wp_proof` is a theorem, no longer an axiom: `Serve_dist.wp_proof : Serve_dist.specN` (no premise since narrow
R1, 2026-12-21; `dist/ServeOnNCLinked.lean`), by `specN_of_split` from
- the auth-off half `Serve_dist.specOffN_holds` (`ServeDistOffLinked.lean`): `specOff_of_kvNR` over `kvNRim_law_of`, at the narrowed
  slots (`∃ γd, srvProcOk` for the peer control; `srvLeaseRdN`, no peers' round tripper);
- the auth-on half `Serve_dist.specOnN_holds`, in the no-crash line: the crash line's `servesOnAt` route with its stable-name bridge
  abstracted (`authKVRuns_of_conv`, `authLeaseRuns_of_conv`, `authAdminRuns_of_conv`, `watchEnt_of_conv`; the crash statements unchanged),
  each conversion at the view directly (the member's names are `Γ.au mid`); `R1Upd` from the member's token registry, which
  `memberUpOnL` now carries (with `cfg.MaxTxnOps' = 128`), supplied by `NewServer.specGAtA`/`NewServer.specG_dist`'s posts.
The theorem includes the stronger watch entry (d4-clientax, R2+G1b) and `opRespRel`'s tie of a put's and a delete's previous key-values
to the request (#100 GAP 4). The axiom's text lacked `leasePeersOk` and was false of Go without it (coordinator-E #92 7587499593); until
narrow R1 the theorem took it as a premise (and putget's and putgetk's top levels with it). Since R1 (2026-12-21) both halves are proved
over `leaseTimeToLive.specPeer` (`specOffNP_holds`, `specOnNP_holds`), linked at `EtcdServer.wp_leaseTimeToLivePeer` proved over
its body since 2026-12-28 (an axiom until then; `leaseTimeToLive.spec` with `leasePeersOk`, `specPeer` without: `isServerReqM`'s peer
URLs at `raftProto` make it true); putget's and putgetk's top-level statements
are `lean`'s (no `leasePeersOk`). Survey and plan:
`/shared/tmp/etcd-grove-d4/dec19/SERVE.md`; #98 7873617837, 7876692666.

## `sort.Sort` near-sorted under a clock-reading `Less`: proved (#90, branch `sort-gap-proof/2026-12-08`)

`sort.«Sort».wp_gapLess : sort.«Sort».gapLessSpec` (`Proof/sort/SortAnyLessLinked.lean`, `Results.lean`, collection `etc/tcb-collections/sort-gap.txt`; the one spec in place in `Spec/sort/SortAnyLess.lean`, `notes/sort-gapless.md` §3's text, `anyLessSpec` defined as its `none` instance): `sort.Sort` leaves a permutation, and under the gap premise (`some g`: each `Less` reads the clock at `t ≤ u ≤ v`, right when true, wrong by at most `v − u` when false) the output is near-sorted within `T1 − T0`. Axioms: Lean's three only; no interim axiom (#90 7507124252). About 3,600 lines (`Proof/sort/NearOrder.lean`, `HeapNear.lean`, `GapSorter.lean`, `GapSpecs.lean`, `*Gap.lean`, `*Range.lean`, `SortGapLess.lean`). `anyLessSpec`'s callers unchanged; the lease's pile-up floor can now use `wp_gapLess` at `some g`. Design and handoff: `notes/sort-gap-proof.md`.

## #92 Distributed crash safety (2026-12-15)

`dist/crash/m1/Results.lean` proves `etcd_safe : etcd_robust.spec`. Members can crash
and restart. The checking clients stay up. Malformed deployments stop during validation.
The environment and execution bounds in `TopLevelRobustness.lean` still apply.
The proof allows leases to expire in every workload (#89). A deployment can combine
`leaseExpiry`, `leaseCatchup` and `leaseRead`. With the token provider enabled, the
deployment runs either `auth` or `authLease` alone.

With auth enabled, applying a committed entry gives the token issuer its physical
log index. The server uses that evidence to bind the stamped request header before
proposing a write.
The proof uses `Serve_dist.specAtOn_live` at boot and obtains the lease bound from
the running member. Peer handling, Watch, RequestProgress and the four auth-on
lease client contracts remain among the theorem's trusted dependencies.

## #92 Stage 1 boot for the deployed member (2026-12-14)

`Skel.etcdBootCOff_real` in `m1/FreshLawGuardedLinked.lean` proves the boot conclusion of
`etcdBootCOff_img` for a well-formed deployment with auth off, lease mode `.none` and retention zero.
The boot premises, environment conditions and receipt bound remain in the statement.
`skel/Results.lean` exports it next to the earlier conditional result.

`NewServer.wp_proofFreshGuarded` installs the writer and transfers its pending writes and snapshot
resources to the running member. `X04.newServerFresh_law_guarded` specializes this constructor to
the deployed member. `Stage1.freshGuarded` supplies the last input of `etcdBootCOff_guardedOf`,
which already includes restart. The proof uses the guarded member throughout.
The earlier list of obligations for `Stage1.Holes` is in [status history](status-history.md).

### WAL obligations for retiring the bootstrap axioms (2026-12-13)

[Review of the four bootstrap posts](https://github.com/mit-pdos/etcd-grove/issues/92#issuecomment-7680134215)
at `f1dba434be9` and [coordinator approval](https://github.com/mit-pdos/etcd-grove/issues/92#issuecomment-7680142606).
The stronger WAL invariant reaches the input and successful output of One, Unserved, Dist and Restart.
The proofs package the returned WAL at the same area. The approval covers the additional ghost state
(`PreZ`, cut and torn authority, pinned `TgtPre`, and lower bytes in `TornHandle`).
The four trusted specifications still assume the following steps of the Go execution.

1. **Create on first start.** Done 2026-12-28: `wal.Create.specSrv` is proved
   (`Proof/go_etcd_io/etcd/server/v3/storage/wal/CreateSrv.lean`) and linked, so the server `Link.lean`'s
   `wp_bootstrap` (the plain first start, where the file system does not fail) has no hypothesis left.
2. **Distributed first start.** From `wal.bootResLeftD`, prove that each successful path
   reaches Create with its precondition. Cover blank backend removal and discard, both
   outcomes of the unnamed directory existence test, and a torn first Save. For paths
   that cannot reach Create, rule out a successful bootstrap return.
3. **Restart.** Derive `walReopened` and its directory, read, area and clean facts from
   the real restart calls. The inputs in `InvRestart.lean:1175,1235` provide the area
   share. `WalReopenLawHolds.lean:48–86` uses the reopened history to produce `wal.restartOk`.

## No-mode N3 m5a: one KV invariant, the auth setting a deployment fact (2026-12-06, branch `nomode-n3-5a-req/2026-12-06`)

`KVNames.au : Bool` is a deployment's auth setting. Every server is built at `E.authMode = .on γa`, and it runs its
auth store, which stays disabled when `au = false`. The merged `kvInv` carries `γk.au = false → noAdminAbove γk.c0 L`.
No admin entry commits at `au = false`: the off permits propose only plain requests, compactions, grants and
revocations (`KVPropOff.lean`), and the admin permits require `γk.au = true`. The auth-off stack is gone:
- the off views `isServer*`;
- `srvKVInvsOff`'s users;
- the apply and request `wp_proofOff`s;
- `NewServer.specOff/At/AtA/M`;
- five exported off results of the etcdserver `Results` (`request_delivered`, `range_linearizable`,
  `range_serializable`, `txn_readonly`, `txn_applied`);
- the off-view v3rpc results (`raftKV_server`, `put/deleteRange/range/txn_end_to_end`) and `grpcCfgOk_of_started`, each
  with an M-view twin.

The auth-off client results were restated at the M views with `hau : ρ.kv.au = false`.

Decisions and texts:
- coordinator-E's rulings on #84: 7460205833, 7460337215, 7462048013, 7462969780, 7463034136, 7462639650, 7465309142.
- The ledger has the m5a entry with its amendments, and design (c).
- The land packet lists every changed text.
- Two axioms were re-keyed with the approved text: `etcd_noRefusal` (`E.authOn = false` → `ρ.kv.au = false`, the view
  `isServerReqM ρ.kv.au`, its docstring argued from `noAdminAbove`) and `etcd_noOtherRefusal` (`isServerReqM ρ.kv.au`).
- No axiom was added or removed, and no `TopLevel*` text changed.

**The stop at `.on γa` (design (c)).** Before m5a only an auth-off stop was proved. `backend.Close` needs the backend's
whole open token, and the auth store holds a quarter of it, which it returns only when the store is abandoned. At
`au = false`, no auth reader can be inside:
- every reader enters `lockedReadTx` with `enabledVerdict … true`;
- `curInv`'s deposits carry that verdict;
- its closed-off branch holds `authHistOff`.

So `authRd_abandon_off` releases the share without reader tickets. (Since 2026-12-28, #102 item 6, a stop takes any auth
setting: `srvStop.scope` is gone.) The auth-store variant of the read-after-close bug is recorded in
`issues/etcd-read-after-backend-close-panic.md`.

**The restart at `.on γa`.** It is ported with the premises `ρ.rd.kv.au = false` and `ρ.rd.kv.lm ≠ .revocable`; every
current restart caller boots at `lm = .none`.

**Pass 2:**
- A fresh non-author text review found no false axiom, and found `noAdminAbove` preserved non-circularly.
- A fresh `nomention` with polarity: every changed reach is pre-only or claims less, except two.
  - `watchSrvAtV` at `.on γa` in `Serve_dist` claims more; that is true in Go, because every recorded auth state is
    disabled.
  - Five axioms (`Serve_dist`, `NewPeerHandler_dist`, `leaseTimeToLive`, `rangeStream`, `AuthInfoFromTLS`) unfold
    to `curInv` through `isServerReadM`'s `authInv`. It is a precondition-only invariant, and none of them enters
    `lockedReadTx`.
- Reports: `/shared/tmp/zeldovich-coordinator/nomode-n3/m5/pass2-review.md`, `pass2-nomention.md`.

**Open, named follow-ups:**
- **The auth-on stop** (`au = true`). It needs an auth-ticket census (design (a): the revocation pool cancellable, the
  gRPC loans returned). Go itself does not guarantee it: a handler still running after a self-stop or a graceful-stop
  timeout can read the closed backend (the issue above).
- **The auth-on restarts** (crash track, E 7460337215).
- **The leased restore.** A restart of a `lm = .revocable` cluster must restore the lessor's items for lease-attached
  keys, which the merged model admits. It is the gap that keeps crash-restart off for lease-using deployments. The 3d-i
  lemmas are ready for it: `kvLeases_nodup`, `imageLeasesOn_recs`, `kvFold_keysLeasesLive` (`RestartLeasesOn.lean`).
- **m7 (mode-free views).** `isServerM`/`isServerC`'s `⌜E.authMode.isOn = true⌝` conjuncts are an interim way to close
  the off arms; they and `authMode` go when m7 makes the views mode-free. These go with them:
  - `authSrvTPAt … true`, one mode-allow row;
  - the handler-level lease clause's dead `E.authOn = false` disjunct.
- **Not done from m5a-texts §7 D7.** `kvSame`/`kvCongr` do not gain `au`/`hist`: the service table never reads
  `Γ.kv.au`, and the tie would make the axioms claim more for no use. A future table entry keyed on it needs it.
- **Kept against §2.** `srvModeOk ds kv`: a restart requires `au = false ∧ lm ≠ .revocable`, a fresh start nothing.
- **Cleanup candidates:**
  - `authSrvTP_off` and `authSrvTPAt_of_TP` (dead);
  - the off modules still imported (`KVApply`, `KVChainOff`, `ApplyCmpArm`, `NewServerAlloc`'s off part,
    `srvKVInvsOff`, `SrvRaft.authOn`);
  - the server's `kv_revLbZ_le` over `kvInvOff` (the client's `kv_revLbZ_leM` replaces it);
  - 64 mode-allow rows that classify nothing.

## Soundness bug: `proto.MarshalIRR` and the `txn.Warn*` warnings read request fields their pre does not own (found 2026-12-06, #84, the review of the strengthened error arm; `MarshalIRR` FIXED by narrowing, R1 option (b′), branch `kvscw-r1/2026-12-06`, and again for the presence-only sub-messages' `unknownFields`, kvscw-r1d; the warnings FIXED by narrowing, option (a′), kvscw-r1a, branch `kvscw-r1aprime/2026-12-06`; fresh non-author review survives, `notes/axiom-review/warn-fix-review-r1a.md`, coordinator-E OK 7460990830)

**What is false.** `proto.MarshalIRR.wp_proof`'s pre `apply.internalRaftRequestIs p rq` owns every exported field
`proto.Marshal` reads but `CompactionRequest.Physical` and `DowngradeVersionTestRequest.Ver`. A program keeps `Ver`'s
points-to and writes it (`""`/a 64 MiB string) from another goroutine while `Marshal` runs: Go reads a torn string
header and dies, which the triple (no footprint over `Ver`, so no race in the model) says returns.
`txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` take the same predicate, and their `String()` formats the whole
request: the same program crashes them.
- **Counterexamples:** `MarshalIRR`: `notes/axiom-review/marshalirr-errarm.md` follow-up (3) (branch `p2-a3/2026-12-06`),
  5/5 `fatal error: fault`. The warnings: `notes/axiom-review/warn-torn-ver.md`, Go `warn-torn-ver-gotest/`, 10/10
  `unsafe.String: ptr is nil and len is not zero`, controls return. Lean triples sketched, not built. Audit rows in
  `notes/audit.md` (its last section); ledger 2026-12-06, R1's entry.
- **Exposure:** every theorem whose trust base has these axioms (the server's proposers, `uberApplier.dispatch`).
  A two-word (torn) race, undefined in Go; etcd never races here: the proposer builds its request, the apply thread
  decodes its own.
- **Fix of `MarshalIRR` (coordinator-E #84 7455878479, option (b′) 7457326070):** its pre is
  `apply.internalRaftRequestFullIs p rq` (`internalRaftRequestIs` ∗ `irrMarshalExtraIs`: both fields `↦□` at some
  value; `apply/InvRequest.lean`), built by the proposers only (`irrNoHdrIs`, `irrIs_of_noHdr`). It only narrows:
  `etc/tcb-report.py`'s `nomention` of the new names finds `MarshalIRR` alone, in its pre.
- **Still false after that fix, fixed again (kvscw-r1d, the review of kvscw-r1c's F1):** it owned every *exported*
  field, but the five presence-only sub-messages (`AuthEnable`, `AuthDisable`, `AuthStatus`, `AuthUserList`,
  `AuthRoleList` requests) have none, and `proto.UnmarshalPbReuse` (proved) rewrites their `unknownFields`, which
  `Marshal` copies: Go faults inside `Marshal` (`notes/axiom-review/marshalirr-uf.md`, Go `marshalirr-uf-gotest/`,
  9/10 and 10/10). `irrMarshalExtraIs` now also owns their `unknownFields` read-only (`apply.presentUfIs`/`ufRoIs`),
  and `EtcdServer.AuthEnable`/`AuthDisable`/`AuthStatus`/`UserList`/`RoleList` (and `AuthEnable.specOn`) take it of
  their request (the Go code passes the caller's struct); for `AuthEnable`, gRPC's decoded request gives it
  (`pbAuthEnableRequest.recv` now owns its `unknownFields` read-only; `v3rpc.authEnable_end_to_end_on`'s pre likewise); so the registration axiom `pbAuthEnableRequestT_reg` now claims, through grpc's `grpcDecOk`, that a decoded `AuthEnableRequest`'s `unknownFields` are read-only, backed by its re-proved `ReqSat`; `nomention`: no other axiom moves, ledger). Not owned still: the `unknownFields` of every message with an
  owned exported field, and the `state`/`sizeCache` cells (no spec writes them without the whole struct, by a grep).
- **The warnings, fixed (option (a′), coordinator-E #84 7457326070 step 2; kvscw-r1a, branch
  `kvscw-r1aprime/2026-12-06`; the fresh non-author review survives, `notes/axiom-review/warn-fix-review-r1a.md`; F4, the atomic `state` stores during formatting, stays the known item shared with `MarshalIRR`):** their pre takes `apply.internalRaftRequestFullIs p rq`
  (with `irrUfIs`, every field `String()` formats, read-only): claims less. They run on the applier side, so the
  full predicate is threaded from the proved decoder (`MustUnmarshalMessage.specIRR`'s post) through `apply.Apply`'s
  method contract, `uberApplier.Apply`/`dispatch` (`apply.irrWrapperFullIs`) and the server state's contracts
  `apply.uberKVC`/`uberAdmC` (`srvUberOn`); the chain's view (`irrWrapperIs`, `applierTriples`) is unchanged. So
  the four server axioms holding `srvUberOn` in their pre (`leaseTimeToLive`, `rangeStream`, `NewPeerHandler_dist`,
  `Serve_dist`) **claim more** (a nested triple's pre, `notes/p2-authn.md` §7): an uber-applier whose `Apply` needs
  the full wrapper. True of Go: the only call of `uberApplier.Apply` is `apply/apply.go:46`, on a request just
  decoded into a fresh local (`notes/axiom-review/warn-fix-full-wrapper.md`); ledger 2026-12-06, the kvscw-r1a entry.

## Soundness bug: `snap.Snapshotter.SaveDBFrom` mints a time receipt for any stream (found 2026-12-06, #88 B10's review; the receipt route FIXED by narrowing, branch `i88-savedb/2026-12-06`; F1, `io.Copy` reading other than through `Read`, FIXED by `http.copyReadsOnly`, branch `i88-savedb-f1`)

**What is false.** `snap.Snapshotter.SaveDBFrom.wp_proof` restores the snapshot directory's new file as
`fileHoldsMDurS`, which holds `bbolt.boltImageRcpt` (a persistent `⧖ t`, the image's txid `≤ t`), while its pre has no
receipt (only the pure `∀ t, Φ (r0 ++ t) → boltImage t D`). A crafted `bytes.NewReader(X)` of a valid image at txid
`2^61` gets `⧖ 2^61` after a few thousand steps; under `ReceiptBoundLe GF (2^60)` that is `False`.
- **Counterexample:** `examples/axiomcx/savedbrcpt` (Go: panics on the saved file's txid `≥ 2^60`, deterministically);
  Lean triple outlined, not built. Branch `axiom/savedbfrom-rcpt` (`612b06659c`), review
  `notes/axiom-review/savedbfrom-rcpt.md`; audit row in `notes/audit.md`.
- **Exposure:** every theorem using `SaveDBFrom` (collections `server`, `etcd-all-single-process`,
  `k8s-all-single-process`). etcd's own caller (`netSnapBundle`'s `readerStreams`) carries no receipt either.
  Older than B10, which widens the crafted-txid window from `[receiptBound, 2^62)` to `[receiptBound, 2^63)`.
- **Fix (coordinator-E #88 7453045710, the T-form approved 7453319411; ledger 2026-12-06):** `SaveDBFrom.spec` takes a
  bound `T` (premise `∀ t, Φ (r0 ++ t) → boltImage t D ∧ boltImageLe t T`) and `⧖ T` in its pre; post unchanged; it only
  narrows. `bbolt.boltImageLe` is new sealed vocabulary (the bound inside `fileRcpt`), `boltImageRcpt_of_le` a proved law.
  etcd's caller gets `⧖ T` from the sender's read transaction through proved code only (bbolt `boltTxLe`/`boltTx_le`,
  `Tx.WriteTo`, backend `snapOpenLe`/`snapshot.WriteTo`, `newSnapshotReaderCloser`, `createMergedSnapshotMessage`,
  `netSnapBundle`, `snapBundleTo`, `SendSnapshot`, `send`, `snapSReq`, `ServeHTTP`); `snapSReq` binds `T` with the
  stream's `Φ` (never a free-standing `∃ T, ⧖ T`); the globality review's five conditions are in the docstrings of
  `SaveDBFrom.spec` and `snapSReq` (`notes/axiom-review/savedbfrom-rcpt.md`, "Fix"). Same axioms (no tcb baseline
  change). The fresh non-author review (`notes/axiom-review/savedbfrom-tform.md`) confirms the receipt fix.
- **F1 (found by that review, 2026-12-06; older than both texts), FIXED on `i88-savedb-f1`.** `io.Copy` (`db.go:47`)
  calls the source's `WriteTo` when it has one (go1.27.3 `io/io.go:410`), and the `*os.File` destination's `ReadFrom`
  unwraps an `*io.LimitedReader` and splices from a source's `SyscallConn` (`os/zero_copy_linux.go`), while
  `http.streamReaderOk` specifies only `Read` (`examples/axiomcx/savedbwriteto`, `savedbcopyreads`). Fix
  (coordinator-E #88 7454061123, 7454361458): `SaveDBFrom`'s pre takes `http.copyReadsOnly rd`, and `http.bodyStream`
  claims it of the server's body once a byte is read (`examples/axiomcx/srvbodytypes`); reviews
  `notes/axiom-review/savedbfrom-copyreads.md`. Related, suspect: the client's `streamHas` (`notes/audit.md`).

## mvcc's image at a commit: `mvccImage_commit.law` and companions (2026-12-05, branch `mvcc-imgcommit/2026-12-05`)

For the server's image certificate (B4-R R4, its item (1), #50 7436522641): the batch lock's holder reads,
at each `Unlock`, the image of the backend's data and keeps it in the lock's invariant, and the
certificate law reads that row at the free point. `EtcdBackend.lean` adds two sealed persistent
predicates and four laws, all proved (`Api/SnapLaws.lean`, exported in `ApiResults`; no axiom):
- `mvccRegd bk`: the store over `bk` is registered at `bk.gx`. It comes from `mvccRegd_open.law`
  (the holder registers a pending store through `storeW_open`; a freezer's loan of the registration is
  excluded by the writer's invariant, hence its `isMvcc` premise);
- `mvccImage_commit.law`: with `mvccRegd`, the lock's resource `mvccW` and the lock's view of the data,
  the data is `mvccImage S L c u` of the writer's own history `L`, and `mvccStLb bk L c` records it;
- `mvccStLb_prefix.law`: two such histories are in prefix order;
- `mvccImage_commitE.law` (in place of `mvccImage_commitSt.law`, 2026-12-05, branch `imgrow/2026-12-05`): the same at
  the client's state `σ` (`σ.log`, `σ.crev`), at any mask `E ⊇ ↑mvccN` (inside bbolt's commit accessor), with a
  fraction of the share; it also gives `σ.pending = none` and `□ mvccRegd bk`.

The writer's resource (`writerRes`), its checked-in state (`writerL`) and the write transaction's core
now carry `⌜LogShape L⌝` (`[[], []] ++ R`, every change non-empty), so the image needs no reachable
state; `storeTxnWrite.End` re-proves it at each commit (`LogShape.append`), `NewStore` and `Restore` at
the start. Next: the consumer's image row in the batch lock (94365971).

## The late reader: `store.hashByRev` proved (2026-12-05, branch `late-reader/2026-12-05`)

`store.hashByRev` (mvcc's `kvstore.go`) takes a reader slot under `s.mu.RLock()`, releases `s.mu`, and
reads the backend through its read transaction until a deferred `tx.RUnlock()`: the slot outlives the
lock that checked it out. The pool (`ReaderLate.lean`) now keeps epochs (`γ.rc`): `readerPool_detach`
turns the slot and its open share into a `lateTicket` of the current epoch while `s.mu` is still held,
and `readerPool_lateIn` takes the ticket back, with the transaction's `RD` and the wand `RD ∗ storeOpen
-∗ storeRT`, for a thread token. For that wand, `keyWalkTx` returns the open share at `RLock`
(`isKeyBackendG`/`isKeyBackendGR`'s last parameter `RO`, default `True`; the store passes `storeOpen`,
the bridge `bOpen`). `unsafeHashByRev.spec`'s post now says `err = nil` (its visitor never fails),
`mvccInit` holds `hashRevSec`'s histogram, and `store.hashByRev.wp_proof` is a theorem (axiom removed;
`mvcc.store.wp_hashByRev` in mvcc's `Link`). Still to do: link the `/members/hashkv` route proofs,
which take `mvcc.api.hashByRev.law`.

## F1's clean of the snapshot directory: the crash route proved (2026-12-04)

`bootstrapSnapDirClean.spec` (a crash restart's `TouchDirAll` and `RemoveMatchFile`s of `member/snap`, over the prefix's
handle `snapDirPre`, coordinator-E's option 2 of #50 7420468359) is **proved**: `bootstrapSnapDirClean.wp_proof`
(`Proof/.../etcdserver/bootstrapSnapDirClean.lean`, branch `snapdir-pin/2026-12-04`), over the pinned steps
(`SnapDirSteps.lean`: the invariant opened around one extension step at the pinned history) and the pinned `os.Remove`,
`os.WriteFile`, `IsDirWriteable`, `ReadDir` and `RemoveMatchFile` (`SnapDir*.lean`, defs tier). It is linked
(`wp_bootstrapSnapDirClean`), and since 2026-12-28 so is the graceful route's law `bootstrapSnapDirCleanOpen.spec`, over the
directory pinned from every share of it.

- **Trusted text (2026-12-04, coordinator-E #50 7426054433, ledger):** `snap.snapDirOwnAt` gains the name-length fact
  beside the no-directory fact, in its form (at the claim's committed bound, so the first start's carve establishes it
  whatever a reused inode's history holds): `RemoveMatchFile`'s `filepath.Join(sd, name)` needs `name` bounded
  (`filepath.Join.spec`), and the file extension does not bound a name's length. `SaveDBFrom`'s and `ReleaseSnapDBs`'s
  axioms are unchanged in text; their meaning gains the fact (etcd writes only `tmp…` and `.touch` there).
- **Candidate change, ours (coordinator-E's option (b), #50 7426054433):** the file extension's semantics
  (`GooseLang/Ext/Fs`) refuses a path component over 255 bytes (`ENAMETOOLONG`, as Linux does: `PathFits`'s note in
  `GooseLang/Ext/Fs/Premises.lean` (renamed 2026-12-05: `GooseLang/Ext/Fs/Assumptions.lean`), `TestNoIoErrNameTooLong`), with a semantics example in `examples/osfs/semantics/` and
  an axiom review. Then a `ReadDir` would return only short names by the semantics, and the fact in `snapDirOwnAt` could
  go. For when a second `ReadDir`-then-`Join` loop needs it.
- **Done earlier (2026-12-04, Upamanyu's approval, #50 7420300151):** the restart driver's swap closes before the new
  `NewServer` runs (`raftSwap.close`), so the graceful route's prefix is sequential in Go.

## Antithesis parity B2: `raft_antithesis_robust_durable` (2026-11-28, branch `antithesis-b2`)

#33's harness (`examples/raft/antithesis`, `notes/antithesis-parity-design.md`) at batch B2's scope:
`raft_antithesis_robust_durable` (`Spec/.../examples/raft/antithesis/TopLevelRobustness.lean`) is
**proved with no hypothesis** (`Proof/.../antithesis/TopLevelRobustness.lean`, over `Link.lean`'s
`wp_MainB2`), replacing B1's theorem in place (one driver program, `driver.go`'s scope constants).

- **Scope**: B1's (3 or 5 servers, non-voters, bootstrapped logs, PreVote/CheckQuorum, reads,
  transfers, loss and duplication, the simulator's limits) plus **restarts** (a node killed at once or
  at one of its next 1-6 reports, restarted from its disk) and **parallel writes** (`-parallel`: a
  leader's sends before its write), each drawn per run. **Batching, AsyncStorageWrites and split
  writes are staged to B2.5** (`notes/antithesis-b25-plan.md`: coordinator-E's decision): our scope
  choice, not a limit of Antithesis's model; nothing is parity with Antithesis until B2.5. No
  snapshots or membership changes (B3).
- **Forwarding** (#44): raft's side landed (`raft.Step` admits a network `MsgProp`); the harness's
  side is pending, so the network still drops every forwarded proposal (`Cluster.send`) and the
  theorem does not cover forwarding.
- **Bounds**: `antStepBound = 2 ^ 61 - 3`; `antThreadBound = 2 ^ 31 - 5` (`nodesWg`, a thread-token
  join, holds the slots lent to the initial node goroutines, at most 5, besides every running one).
- **Link**: generated (`etc/gen-link.py --antithesis`): every B2 proof as a `<fn>+B2` entry beside
  B1's (B1's results stay linked; their proofs are left for a later cleanup).
- **Trust**: Lean's three axioms and raft's protobuf boundary (`proto.*.wp_proof`, `pbEntryC_reg`,
  `pbMessageC_reg`; `etc/tcb-collections/antithesis.txt`), as B1's.

## Perennial's Go type functions in `GoLocalContext` (2026-11-28, branch `golctx-typefns/2026-11-27`)

Perennial `e5c2d6f62` moved `underlying` and `methodSet` out of `GoSemanticsFunctions` into `GoTypeFns`, the
field `typeFns` of `GoLocalContext`, and gave `ExtSemantics.step` the machine's `GoTypeFns` as its first argument
(`wp_extStep` states the step at `GoLocalContext.typeFns`). What moved here:

- the extensions' trusted `Impl.lean` (`AbsDisk`, `Durable`, `Fs`, `IdIssue`, `Net`, `OsFs`, `Udp`), `fsSemWith`,
  `osFsSemWith`, `fsSemWithS` and `TrivialExt`: the argument is ignored, the relations are unchanged;
- `FsSemOk`/`FsStepSat` quantify the step's `{tf : GoTypeFns}`; the pure step lemmas take it as a section variable,
  the statements fed by `wp_extStep` use `GoLocalContext.typeFns`, and `wp_ext_post`'s hypotheses hold for every
  `tf`; the net replay's `MStep` asks the step for every `tf`;
- `[GoLocalContext]` binders in pure sections that use the type functions, fmt's and errors' predicates, `IsPlain`
  or a package's `Assumptions` (never in a section with `HeapGS`, whose instance it would shadow);
  `etc/gen-init.py` emits it for `RpctypesEtcdErrorMethods`.

Trust base unchanged (367 axioms, 0 sorries).

## `etc/lean-check.py`: a spurious kernel error, and a missed error (2026-11-25, open)

Seen by N7-kv (`notes/etcd-dist-n7kv.md`) on fk-lean1's worktree `/home/ubuntu/eg/wt/etcd-safe-n7kv` (branch
`etcd-safe-n7kv`, base `c14f88dec2`), checking files through `/shared/tmp/n7kv-chk.sh` (copy the file, then
`etc/lean-check.py FILE -q` there):

1. **A kernel error plain Lean does not report.** Editing the proof of
   `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/deployment/Deployment__Endpoints.lean`
   (`Deployment.Endpoints.wp_proof`, line 29) and checking it again (incremental, "stopped when the edited
   declaration was done") gave `29:8: error: (kernel) application type mismatch wp_proof._proof_1_13 d k
   (BitVec.toInt v.Members'.len).toNat; argument has type Nat but function has type ∀ (a a : Int), ¬(0 ≤ ↑k %
   ↑18446744073709551616 ∧ 0 ≤ ↑(k + 1) % ↑18446744073709551616) → False`. The same text compiles without
   error under `lake env lean FILE` (`/shared/tmp/n7kv-lean.sh FILE`) and under `lake build`. Likely an
   auxiliary lemma (`_proof_1_13`, from `omega`/`word` abstraction) kept from the elaboration before the edit,
   with a different statement, and reused by the incremental snapshot.
2. **An error missed.** After such edits, a check with `-a` (wait for the whole file) reported 0 errors on a file
   where `lake env lean` reported one.

To reproduce: open a proof whose `word`/`omega` calls produce `_proof_N` auxiliaries, check it, edit a tactic
before one of them so that the auxiliaries are numbered or stated differently, check again. Until fixed,
`lake env lean FILE` (or `lake build`) is the check of record for such files.

## The net examples after the robustness review (2026-11-25, branch `libnet-net/2026-11-25`)

The fixes of #49's "lib-net" report for `net/{acceptloop,duplex,echo,framed,halfclose,preface,shutdown}`
(statements `Net/Spec/github_com/mit_pdos/etcd_grove/examples/net/<ex>/TopLevelRobustness.lean`):

- **Premises**: `Hconns` (no connection) and `[go.BasicIntoValInj]` dropped from all seven: the first
  is `Robust`'s `extsInitGlobal g` for `netExts = [netExt]` (`NetGlobal.init`, the proofs take
  `hig.1`), the second an instance of `go.Semantics` (`go.CoreSemantics.basic_into_val_inj`). Only
  strengthenings; nothing added.
- **Layout and headers**: `TopLevelDefs` imports `Net/GeneratedProof/.../<ex>/cmd/<node>` instead of
  the `wp_main` proofs; the statements lost the unused `{GF}` and instances; each header states the
  extension, D13 (closed world, Linux 7.0 / Go 1.27.3, valid addresses), the one-host reading of the
  `127.0.0.1` addresses, and the trust.
- **Random drivers**: `wire.RandomInt`/`wire.RandomBytes` (over `primitive.RandomUint64`, with specs
  and proofs, `wire/RandomLinked.lean`) draw echo's 5-byte request and 5-16-byte junk, framed's 1-4
  messages of 0-255 bytes and 1-16-byte junk, acceptloop's 1-8 callers (ids 1..N, one `Add(N)`),
  duplex's n in 1-64, halfclose's 0-255-byte request (its protocol's `HcOk` no longer fixes the
  dialer's bytes; `client_check` takes the client's writer half), preface's request byte and 0-3
  junk bytes. A junk node still sends what lets the server move on (echo: at least `reqLen`).
- **Go controls**: `examples/net/<ex>/control_test.go`: a corrupting server makes each client's
  check panic; shutdown's test shows `closeConn`'s three checks run after the node's dial of its own
  listener succeeds, and fire on a mutant connection.

## The raft examples kv, kvreconf, kvdurable and kvdurablenoax retired (2026-11-24, branch `raft-retire/2026-11-24`; approved by Upamanyu on #22, 2026-11-24)

- **Retired** (subsumed by `kvraft_robust`, TCP, and kvraft-udp, UDP; analysis in the coordinator's
  retirement packets): kv (`raft_kv{,N}_porcupine_robust`; 112 Lean files, 17.3k lines; 1408 Go lines),
  kvdurablenoax (RaftNoAx's kvdurable; 276 Lean files incl. RaftNoAx copies only it reached, 51.6k lines;
  2650 Go lines, a Go module), kvdurable (`raft_kvdurable{,N}_porcupine_robust`; 247 files, 38.6k lines;
  2641 Go lines), kvreconf (`raft_kvreconf{,N}_porcupine_robust`; 197 files, 28.3k lines). With them their
  TCB collections, link lists and gen-link modes, goose projects kv/kvdurable/kvdurable-noax, gen-init roots,
  bounds/tier baseline lines, SpecPlan PkgInit modules.
- **Kept**: the Go package `examples/raft/kvreconf` and its translation into `KvRaft/` (kvraft's
  kvreconf-derived proofs, `KvRaft/Proof/.../kvreconf/`, name its types), and project kvreconf's main-tree
  translation of gokv's `trusted_proph` (kvraft's checker). durableExt stays (kvfile, etcdstart).
- **Trust base**: no axiom leaves it: the nine axioms of the three collections (`pbEntryC_reg` and eight
  `proto.*` specs) are raft's, still used by raft, the server, tracecheck and the single-process theorems.
- **RaftNoAx** (P1): rooted at raft's `Link` and the `importable` modules of `etc/api/raft.txt` (but
  `Traced*` and four that do not hold of the noax raftpb, `NOT_NOAX`); four more raft copies (DurableLogView,
  MemstorageApi, NodeInstalls, ReadCtxLaws); its TCB collection's root is its raft `Link`.
- **KvRaft** (P2): its 138 former copies of kvdurablenoax and kvreconf are its own files; copy-part's
  `RENAME_KVRAFT`/`TEXT_FIXES_KVRAFT`/`KVRAFT_REUSED` gone.
- **`BagSend`**: gone (lean's `bagsend-perennial`): the lessor's `revokeExpiredLeases` and kvraft's
  `Replica.request` use Perennial's `bag_nb_send_au` (bca1cd2e5, in the pin).

## `bootstrap`'s stage 4: the WAL's and the raft record's callees (claim #34, 2026-11-25, branch `bootstrap-stage4/2026-11-25`)

Translated with their bodies (`etcdserver.toml`): `bootstrapStorage`, `bootstrapNewWAL`, `bootstrapRaft`,
`bootstrapRaftFromCluster`, `raftConfig` (and the constants `maxSizePerMsg`, `maxInflightMsgs`); the type
`etcdserverpb.Metadata` (`etcdserverpb.toml`). Proved (server `Link.lean`): `bootstrapStorage`,
`bootstrapNewWAL`, `bootstrapRaft`, `bootstrapRaftFromCluster`, `raftConfig`, `bootstrappedWAL.MemoryStorage`
of a fresh WAL record (`specFresh`), `RaftCluster.ID` at a fraction (`specFrac`), `json.Marshal` of a
`*Member` (`MarshalMemberPtr`, over the encoding/json model). `bootGo.memberJSON` is now the model's bytes
(`membership.memberJson`, `memberJSON_eq`), and `MemberIDs()` is `bootGo.ps` (`bootGo.ids_eq_ps`).

The WAL metadata is proved since 2026-12-02: etcd's fork encodes it with a codec of its own (`walmetadata.go`,
`marshalWALMetadata`, proved), which replaced the hypothesis `pbutil.MustMarshalMessage.specMeta` (deleted).

**Hypotheses left** (`?` in the server's `Link.lean`; no axiom, no trust change: `bootstrap` is not linked to
a top-level result), each with what it needs in its spec file:
- `wal.Create.specSrv`: proved 2026-12-28, its precondition corrected (no I/O error, the WAL's name free;
  `notes/specs-only/ledger.md`).
- `zap.Logger.Named`, `NewRaftLoggerZap` (`isLogger` of zap's sugared logger): names-only (zap's `Named`,
  etcd's `zap_raft.go`, zap's `SugaredLogger`).
- (`RaftCluster.MemberIDs.specMem`, `MemberByName.specMem` and `Member.specMem` are proved and linked,
  #85 2026-12-04/05; `MemberIDs.specMem` takes `memIdsOk`, ledger 2026-12-04.)

**Spec changes** (ledger, 2026-11-25): `bootstrapStorage.spec`/`bootstrap.spec` take `cfg.UnsafeNoFsync =
false`; `bootstrapRaft.spec`/`bootstrap.spec` take `bootGo.idRaftOk` (this member's id is not one of raft's
local targets) and `bootGo.urlsNe` (every initial-cluster entry has a peer URL); pure facts of each example's
configuration, for the final stage.

### `bootstrapContract` and `UnsafeNoFsync` (found 2026-11-25; fixed the same day on `bootstrap-final/2026-11-25`)

**Fixed** (coordinator-E's approval, #34; ledger 2026-11-25 "bootCfgOk"): `bootCfgOk`'s sixth conjunct
`cfg.UnsafeNoFsync' = false`, proved by `rfl` in the examples. The `idRaftOk` gap below stays open (the
final stage's conversion, plan §7.10).


`bootstrapContract` (trusted, `InvBoot.lean`, a premise of `NewServer.spec` through `bootPremise`) covers
`cfg.UnsafeNoFsync = true`, where `bootstrapNewWAL` sets the new WAL's `unsafeNoSync` and the open WAL of
`bootOk`'s `Hwal` (`wal.bootOk`: its handle holds `unsafeNoSync ↦ false`) is not the WAL Go has: the contract
is false of Go at such configurations (the examples' configurations set it false, so no conclusion is known
wrong). The fix is a conjunct `cfg.UnsafeNoFsync' = false` of `bootCfgOk` (the examples' `bootCfgOk_of` proves
it by `rfl`), for the owner with the final stage. Likewise `bootOk`'s `rnStartCfg` holds `ConfigValid`, false
at an id raft refuses (`bootGo.idRaftOk`).

## Snapshot guard removal (2026-11-20)

The server follows the elected sender and snapshot source through Raft's
outgoing channel. Bootstrap, `CreateSnapshot` and `ApplySnapshot` each give
the proof the evidence it needs when the next apply job merges a snapshot.
The replay deferral is reachable and has a separate regression test.
[Replay issue](../nonissues/etcd-backward-snapshot-install-panics-watcher.md).

## Raft's two builds: the main tree without `with_tla`, `RaftTla/` with it (2026-11-16, branch `trace-check-merge-lean2`)

`notes/decisions.md`, "One raft proof for both builds". The main tree translates and verifies raft
as etcd ships it (`state_trace_nop.go`: empty trace hooks); every theorem outside `RaftTla/` is about
that build. `RaftTla/` holds raft's own package translated with `-tags with_tla` and the trace
check's harness; its specs and proofs of raft are generated copies of the main tree's
(`etc/gen-raft-tla.py`), so raft is proved once and compiled against both builds. Per tree, by
hand: the logger's contract (`InvTraceLogger`), the eleven hooks' proofs, raft's `Init`, `Link`.
Only the trace check's closed theorems (`raft_tracecheck_safe`, `raft_tracecheck_accepts`,
`RaftTla/Proof/github_com/mit_pdos/etcd_grove/examples/raft/tracecheck/Results.lean`) are about the
`with_tla` build. Where the section below says "the verified raft built with its `with_tla` tag",
read: the same proof, compiled for that build in `RaftTla/`.

## Raft's TLA+ trace validation, by TLC and porcupine (2026-11-08, branch `trace-check`)

`notes/raft-trace-validation.md`. The verified raft built with its `with_tla` tag, driven in
process (`examples/raft/tracecheck`: a deterministic driver over `RawNode`s, and a concurrent
harness of `raft.Node`s with real goroutines, a network and leader changes, the one to prove),
records its own trace events; they are checked by TLC on
upstream's `Traceetcdraft.tla` and by a Go transcription of all of `etcdraft.tla` and
`Traceetcdraft.tla` (`tracecheck/etcdraft`), directly and as a porcupine `NondeterministicModel`.
The transcription's state space equals TLC's under four bounds, and its verdicts (and failing
lines) equal TLC's on 72 traces, mutants included. Plain-configuration traces are matched; four
places where `etcdraft.tla` does not fit raft (restarts, voter demotion, snapshots to followers
that have committed, re-added members' `matchIndex`) make traces with those features fail, by TLC
as by the transcription. Next (the direct checker is the one to prove, porcupine a cross-check): translating raft
with `with_tla`, the trace hooks' specs, and the proof that the checker accepts every trace of the
concurrent harness (the note's "Next").

Since then (the stage's plan, `notes/trace-validation-plan.md`, Draft): raft translated with its
hooks (the local fork commit, `etc/fork-patches/`); the checker core and the harness translated
(project `tracecheck`, S1); the Lean transcription of the TLA+ (S2, agreeing with the Go on 16
traces); the hooks' specs for a nil logger, with the constructors' premise `TraceLoggerOk` (S3
increment 1; Q1 and Q2 of the plan, taken pending the user's veto); S4, the simulation on paper,
Review clean after eleven rounds (`notes/trace-validation-sim.md`); the rounds found the closed
statement false as planned (Q4, Q5 of the plan: the user's), gaps 5-8, and the node-API changes
increment 2 needs (Q6).

2026-11-09 (under `notes/trace-check-goal.md`): Q6's gate (`γ.raft.reTrace`, the sealed
`Cluster.trace`, `interface/` regenerated; full build green, trust base unchanged at 807 axioms and
4 `sorry`s); S5's per-rule simulation lemmas proved (`TraceSimLemmas.lean`: every `StepR` rule's
effect on `R`, raft's `maybeAppend` as the specification's truncate/append/reply steps,
`AdvanceCommitIndex` at the quorum index, the sends, a line with one successor checked alone);
found: the exactness the simulation needs (refusals, commit, heartbeats) comes from code facts at
the hooks, not from `StepR` (which cannot state a refusal's: `toPState` hides a pre-candidate's
leader); S5's Draft begun: the hook paths (the call graph), the trace mode in the node's ghost state
(`NGhost.tr`; Q8, taken pending the user's veto), the capability `trCap` and the traced statements
of the `Commit` path (`TracedHooksDraft.lean`). Then the global steps (pure, proved): a run over the prefix's
parsed lines extends by a line with one successor or a chain of single successors (trace
congruences, bootstrap flags stable under appending, formatted ids parsed back); every node line's,
every send line's and the vote and append-response receive lines' steps; the append request's rounds
(truncation, append, last); the invariants as facts giving `violated = none` (`TraceSim*.lean`).
Then every receive line (append requests through their chains, after a first round: `UpdateTerm`
or a candidate's `ReturnToFollower`, `FirstRound`), the `BecomeFollower` lines (skipped or stepping
down), and the global step of any line effect (`simRun_lineEffect`: `LineEffect`, stated for every
trace and global state where the line could occur, so the per-line lemmas apply as they are); S5's
Draft extended to the other hooks and `send` (`TracedHooksDraft.lean`), review round 1 (six
first-tier findings, repaired; `notes/trace-validation-reviews/s5-r1.md`); layer C's `types.go`
delegated. Then `simInv`'s per-server facts (`srvFacts`, `TraceSimFacts.lean`) and six of the seven
invariants from them, with raft's vote table and three specification invariants (`LeaderEntries`,
`DurInv`, `CommitWithinLeader`; their preservation delegated): `simFx_violated`. Open: `QuorumLogInv`
(the acknowledgement-history copy), the law for bootstrap-named lines after a node's segment (the
laws for sends/node events, receives, `Ready` and bootstrap lines are proved: `trCap_fire`,
`trCap_fire_recv`, `trCap_fire_ready`, `trCap_fire_boot`; review round 2's findings repaired), the
hook-path statements and proofs, S6 (layer C: `types.go` done, `spec.go` delegated), S7 (the
recorder, `Events`, `ConvertEvents` proved; `RunConcurrent`, `Main`, adequacy left).

2026-11-09, Q8 stage 1 (slice 1): the hook-path specs' gate `trOwn` and the untraced instances
(`TracedCap.lean`, the Draft's vocabulary moved there); the hooks' unified specs wait on `stmap` in raft's
package fact and on Q9 (`MessageType.String`'s trust boundary, for `send` and the receive hook)
(`notes/trace-validation-plan.md`, "Q8 stage 1 (slice 1)"). Slice 2: the node-event hooks one spec
for both modes. Slice 3: their direct callers `becomeCandidate`, `becomeFollower`, `maybeCommit` take the
hook's gate from their caller (`HookGate`), their capability forms and the Draft's
`traceCommit.tracedSpec` derived (`TracedHooks.lean`); `becomeLeader`/`appendEntry` wait on `send` (Q9),
`newRaft` on S5, `RawNode.acceptReady` on its open struct, `raft.maybeCommit.tracedSpec` on `QuorumLogInv`
(`notes/trace-validation-plan.md`, "Q8 stage 1 (slice 3)"). Slice 4: the message hooks
(`makeTracingMessage` in full, `traceEvent` with a message, `traceSendMessage`, `traceReceiveMessage`) one
spec for both modes in a lending form, the Draft's two `tracedSpec`s derived; `raft.send` and everything
above it blocked: the queued message cannot be lent out of `ownRaftPhysCV`, whose queues are existential
(a ghost record of the queued message, `NGhost.lq`, proposed) (`notes/trace-validation-plan.md`, "Q8 stage
1 (slice 4)").

## The spec plan: `SpecPlan/` (branch `specs-only`, 2026-11-09; on `lean` as a part since 2026-11-12)

Since 2026-11-12 the part `SpecPlan/` (`SpecPlan/Spec/`, modules `SpecPlan.Spec.*`, a sibling of the real
specs and proofs; `notes/specs-only/merge-log.md`); the real proofs converge toward it (CLAUDE.md,
"The spec plan and convergence"; defects through `notes/specs-only/ledger.md`). Developed on branch
`specs-only`, which held only specs, no proofs (the old `Spec/`, `Proof/`, `interface/`,
`RaftWitness/`, `PorcupineDag/` were deleted there), restated over opaque
predicates and opaque ghost-name types, top-down from the client's linearizability spec
(`SpecPlan/Spec/go_etcd_io/etcd/api/v3/{Model,State}.lean`, `notes/specs-only/top.md`), so that later proofs
need not backtrack to a different intermediate spec when a feature arrives. 30 batches (client,
raft, server, apply/txn/lease/auth, mvcc, backend, bbolt), each drafted by one agent, reviewed by
two others (provability; completeness against every user), repaired, then integrated across batches
by seven integration agents. Every function with an old spec has a new one (plus the internal
helpers the old proofs had); every obligation is a `def … .spec : Prop` (laws included), nothing is
an axiom; all modules build. Each spec carries Users / Proof sketch / Changes / Margin block
comments; each API has Go requirement snippets in `examples/specreq/` (`go vet`-clean; a property a
caller relies on is a `panic` on its violation). Plan and conventions: `notes/specs-only/README.md`;
batch reports `notes/specs-only/batch-*.md`, reviews `notes/specs-only/reviews/`, integration
reports `notes/specs-only/integration-*.md`; the user's decisions to take:
`notes/specs-only/open-questions.md`. Findings filed on that branch: 9 `issues/` with failing Go
tests (among them `raft-commit-lost-with-entries-kept`, a raft safety bug: two different entries
committed at one index after a crash that keeps entries but loses the commit; `etcd-watch-prevkv-
before-created`; `etcd-watch-current-resume-past-event`; `etcd-client-dial-empty-endpoints`; the
leasing range-delete and from-key bugs), and 38 `nonissues/`.

**Where it is (2026-11-09, evening).** After the verification round (`notes/specs-only/verify/R-*`,
`repair-*`, section C of `open-questions.md`) came re-review rounds: re-reviews (`verify/RR-*`),
repairs (`verify/repair2-*`, `repair3-boot`, `cleanup`, `repair4-*`, `repair5-crash`), then three fresh
final re-reviews. Their verdicts: `F-client-api.md` PASS (or PASS WITH OPEN DECISIONS) for W0, 2a, 3h,
3a/3b, 3d, FAIL for 1c, 3c and 2c's lease requests (the `soleMember` row false under `etcdstart`, an
unsound `ltlView`); `F-raft-storage.md` PASS WITH OPEN DECISIONS for R2, R3, 4a, 4c, PASS for 4b,
FAIL for R1 (`raftState ∗ crashed ⊢ False`); `F-server-boot.md` FAIL for the crash story, 2e, 2d, 2f.
Every FAIL was repaired by `repair4-lease`, `repair4-raft-crash` and `repair5-crash`, except raft's
`readyBatch` soundness gap (open, escalated). The crash re-review of those repairs (`verify/F2-crash.md`)
found the crash laws sound (no derivation of `False`, including at `L' = L`) but three realizability
gaps (the install rename's two independent crash laws, `wal.Create`'s fsync window, `member/` never
synced); `repair6-crash.md` fixed the first two (`Snap.snapRen`, `Wal.walCreating`; not yet
re-reviewed) and filed the third (`nonissues/etcd-member-dir-not-synced.md`, under D7). What the crash
story still waits on: D6 (`readyBatch`), D7 (directory-entry durability), and the Perennial gaps
(crash-frame extraction, OsFs `rename`, a WP lemma refuting `crashed`; `notes/perennial-changes.md`).
The full build is OK (3236 Spec modules; on `lean`, `etc/specs-build-all.sh`). The decisions of these rounds, ten of them for the user's
approval first, are `open-questions.md` section D (D1-D8, D31, D32 need approval; D9-D30 others); new
nonissues `etcd-backend-name-lost-restart-panic` and `etcd-member-dir-not-synced` (blocks-proof: yes,
pending D7).

## `authSchemaSrv` proved and linked (auth-schema-srv A1-A7, 2026-11-19)

`etcd_auth_safe`, `etcd_auth3_safe` and `etcd_authN_safe` no longer take `hD22 : ⊢ authSchemaSrv` (A7, approved by the
user 2026-11-19): the auth store's backend contracts are proved by the realization (`etcdserver/AuthReal*.lean`,
`authReal.real_srv`) over the backend's and schema's proofs, and `authStoreKit_on` uses it. Still trusted from that work:
K-c (the claimed part's ⅛ of `γ.rbk`, `rbClaimC` ⅝), `rbPartF`'s ¼ and `newPostK`'s claim tokens, all under `isBackend`
(`notes/auth-schema-srv-a7.md` §3). The history of the refutations and the restatement: `notes/auth-schema-srv-refuted.md`,
`notes/auth-schema-srv-scope.md`. Ported onto lean's backend on 2026-11-19/20 (`notes/auth-schema-srv-port-scope.md`): the backend's puts no longer take an entry-size premise, since the verified bbolt (fork `3f8520bd`) refuses an entry above `bboltEntryMax` (2^28) with `ErrValueTooLarge` and etcd's `unsafePut` turns that error into `lg.Fatal` (`issues/bbolt-max-value-size-unusable.md`, `nonissues/etcd-auth-record-too-large-fatal.md`): a deviation from bbolt v1.5.0 for entries of 256 MiB to 2 GiB, approved by the user (route (d′)).

## Known limitations

- **The server's certificate is alarm-free** (`kv_log_plain_on`: `γk.ch0 = apply.alarmChain true false false`, no capped or
  corrupt layer): no theorem covers a server running with a NOSPACE or CORRUPT alarm set. It also masks a model defect: the
  model's capped step passes every txn through (`KVModelDefs.lean:411-427`) where Go rejects one that costs (`capped.go:37-41`);
  `notes/specs-only/ledger.md`, "2026-12-08, model defect", to fix when the certificate covers an alarmed server.
- **Revocable-lease restarts are not covered** (coordinator-E #84 7543988172, Route P): `srvModeOk` (`MemberDir.lean:103-106`)
  excludes a restart with `lm = .revocable` (at `.stopped`/`.crashed`), so the lease's spent-claim record is the token plus a
  `memberLessor m γl` pin, required only at `.revocable`; `Pf` stays at its default. (C)'s floor is the plan for when such
  restarts are covered. A scope fact, not a gap in the lease proof as stated.
- **The Antithesis harness runs with proposal forwarding disabled** (#33 S4, the owner's decision, 2026-11-23; `notes/antithesis-s4-design.md` §7): `examples/raft/antithesis`'s `raft.Config` sets `DisableProposalForwarding: true`, because raft's proved `raft.Step` covers only local `MsgProp`s (`From = 0 ∨ From = id`). The model check loses essentially nothing (the binding checks nothing of `prop` messages). To undo: widen `raft.Step`/`RawNode.Step` to a network `MsgProp` carrying the proposal resources and fix `ProposeEnd`'s forward arm (§7's option (a)); tracked by #44.
- **Two file extensions coexist, until real bbolt is ported** (the user's decision, 2026-11-12: merge now): the main tree's `os`, `syscall`, `golang.org/x/sys/unix`, `io/fs` and `internal/*` (their trusted models, translations, `Spec`, `Proof`) are the first extension's, `osFsExt` (`GooseLang/Ext/OsFs`, path-keyed, unsynced bytes arbitrary), which real bbolt's proof (`Proof/go_etcd_io/bbolt`) uses; the per-byte extension `fsExt` (`GooseLang/Ext/Fs`, the one reviewed in `notes/axiom-review/fs-v2*.md`, `fs-final.md`, `fs-lean-merge.md`) has its own copies in the part `LinuxFs/`, with the programs proved over it (minibolt, crashlog, walfs). Both are trust base. The port of real bbolt onto `fsExt` is on branch `bbolt-port-wip` (`notes/bbolt-port-plan.md`, its implementation log says where it stands); then the part becomes the main tree's `os` and `GooseLang/Ext/OsFs` goes. (The merge review's finding 1, `os.Rename`'s axiom beside a model, does not arise: the main tree's `os.Rename` is names-only again, as on `lean`, and the part has no `os.Rename` axiom; it returns with the port.)
- **The page-cut rule's environment** (`GooseLang/Ext/Fs/Impl.lean`'s header, "Page cuts"; `notes/axiom-review/fs-config/README.md`): every page of a `pwrite`'s source can be faulted in, and no allocation fails in the write path; both assumed from the kernel source (a memory-cgroup OOM or an `ENOMEM` after a short copy cuts mid-page), not measured.
- **N1, a crash's existence is proved per file only** (`notes/axiom-review/fs-final.md`): `crash_current`, `sectorWhole_reachable` and `P1Sat.p1_crash_exists` give, for a reachable state, a crash keeping every file; a whole `MachineCrash` from every reachable state also needs every committed log entry inside the log and every file the tree names present, invariants `CacheOk` does not carry. It narrows what the theorems cover, not their soundness.
- **P1, assumed for minibolt only** (`LinuxFs/Proof/github_com/mit_pdos/etcd_grove/examples/osfs/bboltfs/BootP1.lean`):
  at a crash, a meta slot (64 bytes at offset 16 of page 0 or 1) of the crash image that validates
  is the slot as of one change (each byte its `valAt` at one stamp). `bootCrashSafety` is over the
  semantics with P1 as the crash filter (`fsExtsSemanticsWithS AnyStep P1`); stated for every file,
  as `FileOkS` has no path. It removes no crash of a real `BootMinibolt` run on the stock-ext4 configuration:
  between two syncs a slot holds one of two states (zeros and `meta(j)` in `init`, `meta(t-2)` and
  `meta(t)` in commit `t`), and no byte-wise mix of any such pair validates except the two states,
  enumerated for every txid up to the 1 GiB bound (`notes/axiom-review/fs-final/p1mix/`; the
  argument in `BootP1.lean`); in general it is bbolt's assumption that a torn meta does not collide
  on its checksum. Never vacuous (`P1Sat.p1_crash_exists`), and other files never make it fail
  (`P1Sat.p1_untouched`).
- **`SectorWhole`, assumed for etcd's WAL only** (`GooseLang/Ext/Fs/Premises.lean` (renamed 2026-12-05: `GooseLang/Ext/Fs/Assumptions.lean`)): each 512-byte
  sector of the WAL's files comes back after a crash as one state of that sector. False of
  the stock-ext4 configuration in general (a `pwrite` torn mid-sector: `notes/axiom-review/fs-v2-r6/e2e/`); etcd's
  WAL relies on it (`isTornEntry`), its own code reaches one of the tearing mechanisms, and no crash
  image of 202 showed it failing (`notes/axiom-review/fs-v2-r6/wal/`,
  `nonissues/etcd-wal-torn-tail-mid-sector.md`). A theorem about the WAL states it as a premise; the
  general semantics never assumes it.
- **At most one change in flight per file** (a stuck restriction of the file extension,
  `GooseLang/Ext/Fs/Impl.lean`, "Races"; round 7, `notes/axiom-review/fs-v2-r7.md`): a `pwrite`,
  `ftruncate`, `fallocate` or `open(O_TRUNC)` is stuck while another change is in flight on the same
  file, and an empty `pwrite` is stuck. Sound by construction (it only removes executions); a program
  that changes one file from two threads at once has no proof. Every client changes each file from
  one thread (`examples/osfs/semantics/data_inflight_changes.go`).

## Soundness bug: the page holding EOF, past the size (found 2026-11-13; FIXED by P1 on branch `wal-p12`, 2026-11-13, pending the user's review)

`GooseLang/Ext/Fs/Impl.lean` keeps the bytes past the size in the page holding the end as their one candidate at a sync (`OsFile.synced`) and announces no zero there between syncs; ext4 zeroes them at every writeback of that page (`ext4_bio_write_folio`, `fs/ext4/page-io.c:476-483` at v7.0). Measured on the stock-ext4 configuration (`notes/axiom-review/eof-page/eof.sh pl-wb-zero`): a crash image of size 5020 reads `00` at bytes 5010..5019, where the model allows only the stale `53` or the written `43`. The model excludes a real outcome of unsynced bytes past the last synced size; no proved client relies on such a byte being non-zero as far as known (every one treats unsynced bytes as possibly torn), but none was checked. Proposal P1 (`notes/axiom-review/eof-page.md`): `CrashFile` lets a byte at or past `sizeLo` come back zero; with it P2, `ftruncate` zeroing the rest of the old end's page (what the WAL's proof needs after `ZeroToEnd`). Both trusted, for the user's review.


**Fixed (P1, branch `wal-p12`, pending the user's review).** `CrashFile` now lets a byte at or past `sizeLo` (the smallest size since the last sync) come back zero, whatever its candidates (`(∃ s, (img b, s) ∈ f.cand b) ∨ (f.sizeLo ≤ b ∧ img b = 0)`; the header's "Writeback zeroes the page holding the end past the size"; Go example `examples/osfs/semantics/data_writeback_tail_zeros.go`; `Tests.lean`: `crash_wb_tail_zero`). The bug was in what is on `lean`: minibolt's, crashlog's and walfs's crash results were proved over a crash relation missing this outcome. Repaired with it: `Bridge.crash_byte`/`crash_keeps`, `FileCrashedR` (a run's byte one of its candidates or, at or past `m.lo`, zero), `CrashWrite` (`WriteCrash` gains the zero disjunct; `crashed_dur` takes `b < M.lo`), crashlog (`crash_W2` takes `8 ≤ m.lo`, true after its sync), walfs (`synced_good`, `dataGood_start`, `start_key`: bytes below the synced size), minibolt (`CrashImg.byte` gains the disjunct; `crashImg_clean`/`slotK_same`/`image_take_drop` take the byte below `vmeta.lo`, which every use meets: the metas and root pages are below `lo`), the WAL's `durable_img`; `Tests.crash_after_sync` now says the contents (not the page past the size) are as synced; `P1Sat.p1_untouched` (minibolt's premise P1 never fails on an untouched file) holds for a slot below the file's synced size only (past it a writeback can tear an untouched slot, which P1 assumes does not validate, as of any torn slot). No closed theorem's statement changed otherwise; every module importing `Impl.lean` rebuilt. P2 (precision, `ftruncate` zeroing the rest of the old end's page) is implemented on the same branch, also pending the user's review (`eof-page.md`, "Dispositions"); the WAL's ghost fact that turns it into durable zeros after `ZeroToEnd` and `Fdatasync` is the next unit.
## Premise fixes 7: contexts' `Value`, the stream handler's error, `Changer.apply` (2026-11-11, branch `premise-fixes-7`)

Part C: raft `Changer.apply` (both trees) no longer takes `raftpb.ConfChangeType.String.spec`; its
four files are deleted (-1 axiom: 865, 5 sorries).

Part B: the gRPC stream contracts (`InvGrpcStream.lean`) require `srvErrOk` of a stream handler's
error and give `statusErrOk` of `Recv`'s, as HS-6 did for unary calls; `watchServer.Watch`,
`recvLoop`, `_Watch_Watch_Handler`, `newStreamInterceptor` proved to them;
`rpctypes.ErrGRPCWatchCanceled_init`'s post gains `statusErrOk` (Q1).

Part A, client and k8s side: a trusted statement that reads a context's `Value` at a library key
takes a fact of it (`Proof/context/LibKeys.lean`, `Proof/k8s_io/apiserver/pkg/audit/CtxKeys.lean`:
`context.valueAt`, the opaque library-made `transportMD`/`builtRawMD`/`transportPeer`/`otelSpan`/
`builtTrace`, `libCtxOk`, `k8sCtxOk`); restated `grpcRunCtx`, `logUnaryRequestStats`,
`AppendToOutgoingContext`, `WithRequireLeader`, `WithTimeoutBackgroundMd`, `GetAuditIDTruncated`,
k8s `tracing.SpanFromContext`/`Start`, `HistogramVec.WithContext`. No closed theorem's text changed.
k8s `tracing.Span.End`/`AddEvent` (unchanged, `sp ≠ null`) are now backed by the restated
producers of their spans.

Open, for premise-fixes-8 (Q2): `FromIncomingContext`, `AuthInfoFromTLS`, `isReqAuth`/
`isReqAuthBound` (false when `ClientCertAuthEnabled`), `Invoke`/`NewStream`'s
`ctx.Value(mdOutgoingKey)`, `FromOutgoingContext`, `watchCtx`'s outgoing-metadata clause,
`streamKeyFromCtx`'s margin, `WithCancelTodo`'s missing `Value` fact. `notes/decisions.md`, "Premise
fixes 7"; Scope `/shared/tmp/premise-fixes-7/scope.md`.

## Premise fixes 6: `errors.IsCtxErr`, the zap logger family, `fmt`'s verbs (2026-11-11, branch `premise-fixes-6`)

Part B (landed): `errors.IsCtxErr` takes `context.isCtxErr err` in place of `isTypedErr err`
(refuted, `notes/axiom-review/isctxerr.md`); `watchServer.Watch`'s first `errors.Is`, on grpc's
`Recv` error, uses the proved `errors.Is` over `streamErr` instead; `notes/decisions.md`, "Premise
fixes 6, part B".

Part A, the zap logger family (`notes/axiom-review/{zap-zero,logger-family}.md`, both repaired): a
logger premise is `zapLoggerOk lg` (`Spec/go_uber_org/zap/Defs.lean`, given only by the
constructors) where Go logs through `lg`, `zapLoggerOrNil lg` where Go checks nil or replaces it by
`zap.NewNop()`, and `⌜lg ≠ null⌝` only where Go reaches `Panic` alone (D4). zap's 6 logger specs
and the 24 open family axioms are restated (13 by text, 11 through the predicate they hold; the
count unchanged); `bootOk` asserts the snapshotter's logger (D1) and `bv.lg' = cfg.Logger'` (the
raft node's logger; approved change to the closed contract); the backend API and the frozen mvcc
API take `zapLoggerOrNil` (D2a/D2b, the user). Deferred: the `lgMu` reader slots of `s.Logger()`
(D3, bounds follow-up), `NewBackendQuota`'s nil-`be`/`Cost(nil)` gaps (D5). Go test
`examples/premisefix/zaplogger`.

Part D: `fmt.argsOk mv format xs` checks each argument at its directive's verb (`fmt.fmtDirectives`,
`fmt.argOkAt`): `fmt.argOk` (the `Error()`/`String()` disjuncts) only under a method verb other than
`%#v`, nil/`ArgWf` or a named integer without `Format` otherwise. Go test
`examples/premisefix/fmtarg`. Follow-up: raft `Changer.apply`'s `ConfChangeType.String.spec`
hypothesis is now unused.

Part C: `notes/audit.md` refreshed (the Scope's rows). `notes/decisions.md`, "Premise fixes 6,
parts A and D"; Scope `/shared/tmp/premise-fixes-6/scope.md`.


## Premise fixes 4: the closed theorems' premise bags, round 2 (2026-11-10, branch `premise-fixes-4`)

From the round-2 premise attack on `etcd_partition_safe` (etcd-grove-81's decisions under the
user's delegation; `notes/decisions.md`, "Premise fixes 4"):

- **`rnSetLoggerOk` was false in the model** (critical: a conjunct of `etcdstart.commonPremises`, so
  every etcd closed theorem was vacuous). It stated `{{ True }} raft.SetLogger l {{ True }}` of a
  translated body that locks `raftLoggerMu` and stores to `raftLogger`, whose ownership raft's
  initializer dropped. Now raft's `isInitialized` keeps `raftLoggerMu` owning `raftLogger`,
  `SetLogger.spec` (`{{ isPkgInit raft }}`) is proved and linked, and the conjunct is gone from every
  bag: the closed theorems lost a premise.
- **A sweep of every bag** found no other triple about a translated function or global that the
  model cannot satisfy.
- **`http.mux_handlerOk_spec`**: Go 1.27's `ServeMux` redirects with `307` (was `301`) and runs no
  handler for a redirected path (`muxRoute`: the trailing-slash redirect, an unclean path but for
  `CONNECT`); **`NewRequest_spec`** takes a path starting with `/` (Go sends `""` as `/`);
  **`fmt.argOk`**'s `Error()` disjunct excludes a `Format` method, its `String()` one `Format` and
  `Error`. Go tests: `examples/premisefix/{httpmux,httppath,fmtarg}` (gates step 9).
- **The Format fact downstream**: `http.errStrOk`, cache's `errStrOk`, `statusErrOk`,
  `isEtcdProgressNotifier`'s error clause and `errLeaf` carry `methodSet _.ty !! "Format" = none`;
  three trusted statements gain it (`rpctypes.ErrCompacted_init`, `ErrFutureRev_init` with
  `rpctypesInit`, `bcrypt.GenerateFromPassword`'s error clause), backed by `fmtarg`'s
  `TestNoFormatter`.

**Caveats of the closed theorems** (the round-2 attack's CM-1, CM-5):

- *"No panic" is not "no exit".* zap's `Logger.Fatal` calls `os.Exit(1)` (even on `zap.NewNop()`),
  which Perennial models as an angelic exit (`Fatal`'s spec: post `False`): only the calling thread
  stops in the model. The verified code reaches it (`raftNode.start` on a WAL `Save`/`Sync` error,
  `batchTx.commit` on a bbolt commit error). An exit yields no `Illegal` verdict, so linearizability
  stands; the main thread's result is claimed of executions that do not exit.
- *`Hprem` is unproved trust about real code* (D13b), a hypothesis, not in `#print axioms`. What the
  bags hold after the sweep: each member's `bootstrapContract` (etcd's `bootstrap`, names-only; its
  post includes `#Hmembers`, a triple of the translated `RaftCluster.Members` stronger than its
  proved spec, and `#Hsz`, `mvcc.keySized`, whose truth etcd-grove-81 is settling separately),
  `bootMarshal` (`proto.Marshal`, names-only), `rnLoggerZapOk`, `rnTimeoutDetectorOk`,
  `rnNewStorageOk` (names-only callees), `v3rpc.runsNoRequireLeader` (a fact of the deployment).
  Beside the bags, the closed theorems take `ContextReadErrs` and (the watch's) `ContextErrsClient`,
  claims about `context`'s translated globals (provable from Perennial's `context.isInit` but for
  `descs`, which rests on the opaque `errDesc` and is read per location: `read/Init.lean`), and
  bboltfs's `Hinit_wp` (its translated initializer's spec). All go to a later stage.

## R2d'a: a restart at σ.b = 0 (2026-11-07, etcd-grove-83, branch `r2dp`; frozen after fixes, tag `r2dpa-frozen` to be set at landing)

`notes/restart-plan.md`, "R2d'a restart-only premises", "Swap batch 1"-"5" and "R2d'a Freeze fixes";
the Freeze package `/shared/tmp/r2dpa-freeze-package.md`; the user approved "freeze after fixes"
(2026-11-07, via etcd-grove-82).

- **Correction (2026-11-07, etcd-grove-83; the user's decision via etcd-grove-82: correct now, fix in
  R2d'b; `notes/decisions.md`, "R2d'a's disclosure corrected (2026-11-07)"; the runs:
  `notes/r2db-scope.md` §10 on branch `r2db`).** **R2d'a's restart triple is vacuous on most
  restarts.** Row 3 (`rnWalCommitAbove`) is false at the start of any restart whose stopping
  incarnation applied past the commit of its last entry-writing `Ready`, which is almost every
  restart after a quiet stop (its `∀ σ` takes any `σ` with `StorageHolds S σ`, which allows
  `σ.commit = S.wcommit`, and a commit-only `Ready` leaves `wcommit` below the applied index); R2d'b
  restates it (Q31). `Hwpend` is false of every restarted run (`A₀ ≠ []`) in which the member is
  later elected, at any term above its restored term and at any time in the incarnation, and
  snapshots a follower (its `n` is free, `n = 0` meets the guard, and the token is never consumed);
  R2d'b restates it so its window is tied to the replay, and R2s removes it. Rows 2 and 4 are true of
  Go (row 2 after a graceful stop; the crash case is open) but not derivable from raft's API; R2d'b
  derives them. Rows 5-8 are R2d'b's. A first start (`a0 = []`) is unaffected, and no closed theorem
  carries these premises. The bullets below are the disclosure as frozen; where they say otherwise,
  this one supersedes them.

- **S1 (2026-11-11, branch `restart-s1`): rows 2-3 fixed.** Row 3 deleted and row 2 derived
  (`rnRestartOk_winAbove`): `rnRestartOk`'s restart disjunct carries `snap0 ≤ |a0| ≤ commit0` (names
  fixed when the node is built; graceful-only), the loop's token the proved fact `commit0 ≤ p.Commit'`
  (crash-proof). The restart triple's premises other than row 1 (`Hwpend`) are now true of a
  graceful image (`raftNode.stop.spec`'s post gives `|a0| ≤ σ.commit`); row 1 still makes it false
  on a class of runs (S7). `notes/decisions.md`, "Restart S1".

- **S4 (2026-11-12, branch `restart-s4`): any WAL snapshot index.** The hubs carry the restart point:
  `srvRunRestartR` is `∃ A₀ P`, Go's start log `P <+: A₀` (the storage's snapshot at `|P|`, its term
  `P`'s last, the loop's and the apply side's tokens at `P`), and `isServerBuiltC`'s `srvBuiltRestartR`
  the same with the apply thread's resources at `γn.a0` (`applyBuiltR`); `start` derives rows 6-7 from
  row 8 (`srvRunRows_of_rn`, Q38 (a)); `run` proved at `⟨|P|, A₀⟩`. `run.spec`, `start.spec`,
  `Start.spec`: texts unchanged, meanings widened (a first start is `P = []`). The bullet below is
  superseded in its scope; `NewServer` still builds only a first start (S6). `notes/decisions.md`,
  "Restart S4".
- **Scope: `σ.b = 0` only**, a restart before the WAL's first snapshot (`ai₀ = 0`, `γn.pre = []`;
  Q24 (c), approved by the user): the backend's ghost log `A₀ = γn.a0` is replayed through the window
  `(0, |A₀|]`. A member restarting after its first snapshot (Go's default `SnapshotCount`, any
  long-running member) is not covered: R2d'b.
- **The swap (Q30, approved by the user)**: the frozen names now mean the restart. `run.spec` (text
  unchanged) is over `isServerRunC`, whose start conjuncts are `HRr ∷ srvRunRestartR` (a first start
  gives it, `srvRunRestartR_first`); `applyEntryNormal.spec` (its `v3 = false` case the replay),
  `applyConfChange.spec`, `applySnapshot.specSnapM`, `applyAll.specSnapM`/`specBatch`,
  `apply.spec`, `applyEntries.specBatch` and `stopCleanupImage.spec` are the restart forms, a first
  start their instance (stronger at every existing caller: `apply`/`applyEntries` at callers with
  `ai0 ≤ ciEff`, which `applyAll` supplies). The exported results keep their text with the stronger
  meaning. `isServerRun`/`isServerRunOn` and `applyResC` deleted.
- **Eight restart-only premises**, each proved or vacuous at a first start; no closed theorem
  assumes one, and R2e's closed theorem must carry none: (1) `Hwpend`/`srvWinPend`: **false of some
  default-flag Go runs (replays over 1 MB with a mid-replay election); R2s removes it** (no producer
  can supply it; not R2d'b) (superseded 2026-11-07 by the correction above: false of every restarted
  run in which the member is later elected and snapshots a follower; R2d'b restates it, R2s removes
  it); (2) `rnWinInstallAbove`; (3) `rnWalCommitAbove` (superseded 2026-11-07: false at the start of
  most restarts, see the correction above); (4) `rnSnapTermAbove`;
  (5) raft's commit at the start `≥ |a0|` (no conjunct of its own); (6) `ai₀ + |A₀| + 1 < 2^64`;
  (7) `A₀`'s entries `EntryNormal`/`EntryConfChange` (etcd proposes only v1 `ConfChange`s; a WAL
  another tool wrote with an `EntryConfChangeV2` is outside, and Go panics on it); (8)
  `srvRLogLb γ.srv γ.a0`, `A₀` cluster-committed.
- **Vacuity** (as of 2026-11-07; resolved: `pbEnc_ok` deleted by per-type stage A, 2026-11-10, the grpc models and pool fixed by stages A and B, 2026-11-12): 17 of the 23 `_safe` roots rested on `pbEnc_ok` (inconsistent, lean `cffe36ea9d`) and the
  refuted grpc message-model axioms; the restart results are vacuous until the per-type fix lands
  (the sections "Soundness bug: `pbEnc_ok` is inconsistent" and "Soundness bug: grpc's message
  models").
- **Trust base**: no new axiom or `sorry` (817 axioms, 4 `sorry`s at the branch; 815 after merging
  errany-remove). One axiom claims more: `membership.clusterImageOk_restModel.wp_proof` takes any
  in-memory members with the model's ids (Q26 (a), approved by the user; `axiom`-skill review
  `notes/axiom-review/clusterimage-ids.md`: survives, on paper).
- **Next**: R2d'b discharges rows 2-8 (row 2 with raft's API or R2s, from R2d'b's row 5) and covers
  `σ.b > 0`; R2s removes `Hwpend` (row 1). (Superseded 2026-11-07 by the correction above: R2d'b
  restates row 3 (Q31) and `Hwpend`, derives rows 2 and 4, and discharges 5-8; R2s removes `Hwpend`.) Before landing (the coordinator's): merge `lean` (tip past
  `ad87892323`, errany-remove), `etc/gates.sh`, `etc/land.sh`, then the tag `r2dpa-frozen`.

## Soundness bugs: `grpc.serve`'s handler pool and `pbEnc` across heaps (found 2026-11-07; FIXED: `pbEnc` by per-type stage A, lean `de9c19e020` 2026-11-10, the axiom deleted; the pool by per-type stage B, lean `51e51adb99` 2026-11-12)

Both are false at the **genuine** message models, so the per-type registry alone does not fix them
(`notes/per-type-blockers.md`):

- **The handler pool.** `grpc.serve`/`grpc.serveStream` take the pool `S`, `n` from the caller. At
  `S := ⌜False⌝`, `n := 0`, any handler meets any spec, and `Invoke` at Compaction is proved never to
  succeed (`axiom/grpc-serve-pool`, `1ad2cc63a0`). Reach: 42 exported results, 17 `*_safe`.
- **The encoding.** `pbEnc` is keyed by `(type, address)`. Two worlds holding different entries at
  one address make `pbEnc_ok` at `pbEntry` give `False` (`axiom/pbenc-heaps`, `0d40894e13`, `#print
  axioms` Lean's three plus `pbEnc_ok`). Reach as `pbEnc_ok`'s.

The fixes (the user's decision via etcd-grove-82): the pool tied to `threadTok` and adequacy's bound;
the encoding keyed on the frozen wire content, with `pbEnc_ok` derived from one `_sat` per
registered type.

**Known overclaim, same axiom (found 2026-11-11, stage B's CP1a re-verification; until B1b deletes
`grpc.serveStream`).** `grpc.serveStream` (`InvGrpcStream.lean:1136`) runs every `sregs` entry through
the stream interceptor chain. Go calls the handler of a stream descriptor that sets neither
`ClientStreams` nor `ServerStreams` directly, without the interceptor (`server.go:1446-1450`, Go
test T10b in `examples/stageb/grpcruns/`), and nothing in `RegisterService` or `grpcSrvNew` excludes
such a descriptor. etcd's own stream descriptors (Watch, LeaseKeepAlive, Snapshot, health Watch) all
set a flag, so no result's program is affected, but the axiom claims more than Go for an unflagged
one. B1b replaces it with the trusted `Serve` model under `RegisterService`'s stream-flag premise,
carried in `grpcSrvNew`'s docstring (`notes/decisions.md`, "Stage B: the stream-flag premise").

**Closed 2026-11-12: the level-0 claim of `lessor.Renew`/`leaseTimeToLive`** (recorded 2026-11-11 as a known
overclaim, now in `notes/status-history.md`). `leaseTimeToLive` has no checkpointer path and its follower path takes no read
lock that a pool lends: the docstring argues it, the triple is unchanged. `Renew`'s checkpointer path is out of the model:
`le.cp` is `nil` in `lessorExtra`, since `NewServer.spec` takes `LeaseCheckpoint` off (`featureIs`, from
`NewDefaultServerFeatureGate`'s post) and nothing offers `SetCheckpointer` a contract (`lessorCkptOk` deleted).
`notes/decisions.md`, "Stage B: the lessor's checkpointer is nil". **Premise removed** (2026-11-12, after stage B):
`ckptEffectsOk`, the opaque premise of `NewLessor` and about 33 closed results, covered no call of any closed program
(the loop's `findDueScheduledCheckpoints` returns `nil` with `cp` nil, `lessor.go:772-775`, and `Renew` never calls `cp`),
and is deleted (`notes/decisions.md`, "Deleting `ckptEffectsOk`").

**Follow-ups of stage B (not in stage B; etcd-grove-81, 2026-11-12):** (1) delete `ckptEffectsOk` (above; done 2026-11-12);
(2) `EtcdServer.purgeFile.spec` takes no `lgMu` slot or thread token, though Go calls `s.Logger()` (the `lgMu`
read lock) and starts a goroutine; `adjustTicks` reads `Logger()` the same way. Low severity: no false conclusion
today; reaches 67 roots. (3) The `axiom-tok` gate's keys should name the binder path, so that an entry cannot
silently accept a future real duplication inside `isServerReadM` (the five server entries of
`etc/axiom-tok-allow.txt`, triaged 2026-11-12 as artefacts, match by atom and counts only).

## Axiom sweep batch 3: start tokens, the lessor, the snapshot stream, membership (2026-11-07, etcd-grove-56; repairs decided, not started)

Batch 3 of the sweep, plus two follow-ups: the alias attack on start tokens other than the WAL's, and
the survey of the logger family. Attacks only, Go first (go1.27.3, under a 32 GiB cap); no Lean was
built (the Lean side of each refutation is a sketch in its report). Go is cited at the etcd pin
`673da07c8f`. Note that `.lake/go-src/etcd` is checked out at `249d76bea7`, not the pin; every Go
test built against the pinned module. Each counterexample program stays on its `axiom/<slug>`
branch, and the reports are in `notes/axiom-review/`. No closed theorem's own statement is known
false: etcd and the examples meet the missing premises. What fails is each axiom's general claim,
which a new program can use.

| target | what is false | counterexample (branch) | report |
|---|---|---|---|
| B3-1 `goose_adequacy_start`'s `Ds` part (`walDirFresh`, `walDirsAbsent`) | `Ds.Nodup` is per string: `x.etcd/member/wal` and `/proc/self/cwd/x.etcd/member/wal` name one directory, so a "fresh" one-member cluster restarts a stopped follower and serves its key (20/20) | `axiom/waldiralias` `2715fea00e` | `wal-tokens.md` |
| B3-1 follow-up, its `As` part (`addrsUnclaimed`, `netAddrFree`) | `"localhost:p"` and `"[::1]:p"` both listen, and a dial of the first reaches the second (31/31); also, no premise says the data directory starts without a backend file, while `bootstrapContract` claims an empty first-start backend (10/10) | `axiom/netaddralias` `d79865bae2` | `alias-tokens.md` |
| B3-2 `lease.lessor.{Promote,scheduleCheckpointIfNeeded}` | `NewLessor` takes any non-null logger; a zero `zap.Logger` panics at `lessor.go:760`'s Debug, through the proved `Grant` too (10/10 each); **fixed 2026-11-10**: `NewLessor`'s pre and `lessorCfg` carry `lg = null ∨ zapLoggerOk lg` | `axiom/lessormethods` `6ecf5a6e91` | `lessor-methods.md` |
| B3-3 `snap.NewMessage`, `snap.Message.{CloseWithError,fields}`, `io.Pipe`/`PipeWriter.CloseWithError`, `io.MultiReader` | `NewMessage` of a nil reader (its close panics) or a negative size (`TotalSize ≥ 0` false); the pipe hands back `T` after `Message.CloseWithError` closed the reader end (program-level `False`); `MultiReader`'s "nothing written past `n`" against the exact-size wrapper (20/20 each) | `axiom/snapstream` `9bef1b0a02` | `snap-stream.md` |
| logger family (survey) | 27 axioms false at `&zap.Logger{}` (17 without a zap axiom); `adjustTicks`/`purgeFile` take no premise on `s` (`&EtcdServer{}`) (**repaired**, premise fixes 6, 2026-11-11: `zapLoggerOk`/`zapLoggerOrNil`, `srvLoggerOk`) | none (survey) | `logger-family.md` |

These survive:
- `walFiles`: no exported consumer yet. `purgeFile.spec` lacks `walPurgeRight`, and `Release.spec`
  lacks `walBaseLb`; both gaps are latent until the restart contract lands.
- `backend.pathOwn`: an aliased data directory is B3-1's case, and a second open hangs on bbolt's
  lock.
- `lease.lessor.{Demote,Stop}` and `lessorStopTok`.
- `snap.Message.{CloseNotify,GetTo}` and `snap.Snapshotter.SaveDBFrom`.
- `membership.RaftCluster.{Recover,SetBackend,String,updateMembershipMetric}`, `v3alarm.NewAlarmStore`
  and `AlarmStore.restore`.
- `membership.clusterImageOk_restModel`: it survives, but its statement is stronger than its
  argument. Nothing ties a committed `ClusterVersionSet` to the server's version, which `Recover`'s
  `MustDetectDowngrade` checks. No program can use that, outside the server's own proofs.

Not tried:
- `backend.snapshot.WriteTo` failing before its first `Write`, which would close the snapshot while
  `createMergedSnapshotMessage` reads its `Size()`.
- `httpProtoFree`, which has the same per-string shape as the address tokens.

Two nonissues were found: `etcd-bootstrap-wal-exist-before-lock` and
`etcd-lease-revoke-twice-no-range-deleter`. They are written on branch `axiom/sweep-b3` and land with
sweep repairs 1.

The user's decisions via etcd-grove-82 (2026-11-07): all of the above join "sweep repairs 1".
- The strings of `Ds` name pairwise distinct directories for the whole run, and no other string the
  program uses names one of them. This is a premise of `goose_adequacy_start` and `walDirsAbsent`.
- `walDirsAbsent` widens to the whole data directory: no WAL and no backend file at start.
- Listened and reserved addresses are canonical numeric `IP:port` literals.
- `zapLoggerOk` is carried by every producer of the logger family, with `NewLessor`'s pre and
  `lessorCfg` (`lg = null ∨ zapLoggerOk lg`), `ownTrace` and `bootOk`'s `isLogger`. `adjustTicks`
  and `purgeFile` get a premise on `s`.
- `NewMessage` takes a close contract that the pipe hands out with `readerStreams`, and a size
  premise. `streamReaderOk` allows scratch writes past `n`.
- `clusterImageOk_restModel` takes a premise that every `ClusterVersionSet` in the log is
  `semverAtMostServer`.
- The not-tried targets above are part of the repairs' Scope.

`grpclog.SetLoggerV2` (any `LoggerV2`, with no premise) goes to the per-type stage's list.

## Axiom sweep batch 1: six trust-boundary families refuted on the Go side (2026-11-07; repairs decided, not started)

The sweep attacked the targets of `notes/axiom-review/sweep-plan-review.md`'s revised order. Each
counterexample below is a Go program that meets the axioms' premises and panics in Go (go1.27.3, the
pinned libraries). The Lean proofs are built for `ValueStartTime` and the k8s initializers (closed form); the others are Go-side with a proof sketch, by the user's decision. **Every result
that lists one of these axioms rests on a false axiom until the repair lands.** "Reach" counts
linked / exported / `*_safe` results from `.lake/tcb.json` at `158829a8b9`.

| axioms | what is false | reach | report |
|---|---|---|---|
| `zap.Logger.{Debug,Info,Warn,Error,Fatal,Check}`, `zapcore.CheckedEntry.Write` | a zero `Logger` meets `l ≠ null` and panics on its nil core; `Write` twice panics (**repaired**: `Write` by R1-2, 2026-11-07; the logger methods by premise fixes 6, 2026-11-11: `zapLoggerOk l`, `Panic` keeps `≠ null`) | 407 / 112 / 17 | `zap-zero.md` |
| `errors.IsCtxErr` | `isTypedErr` admits an error whose `Unwrap`/`Is` panics (**repaired**, premise fixes 6, 2026-11-11: `isCtxErr err`) | 137 / 55 / 17 | `isctxerr.md` |
| `context.ValueStartTime` | `WithValue` may store an `int` under the start-time key (refuted in Lean, `93b6c79a6b`) | 114 / 51 / 17 | `valuestarttime.md` |
| `backend.ValidateCalled*`, `backend.VerifyBackendConsistency` | panic when `ETCD_VERIFY` is set; no premise mentions it | 97 / 46 / 17 | `etcd-verify.md` |
| `http.Handle_ok`, `http.NewServeMux_ok` | `Handle` panics on an empty, unparsable or conflicting pattern or a nil handler | 26 / 12 / 6 | `http-handle.md` |
| k8s `DefaultFeatureGate_init`, `DefaultFeatureSupportChecker_init` | `Enabled` of an unregistered feature and `CheckClient` of a nil client panic (closed theorems refuted in Lean, `2517143f5f`) | 4 / 4 / 4 | `k8s-featureinit.md` |

None of these is a bug in etcd: etcd's own calls meet the missing premises (a constructed logger,
context errors, a checked type assertion, `ETCD_VERIFY` unset, literal patterns, registered
features). The axioms just do not say so.

The user's decisions via etcd-grove-82 (2026-11-07):

- the repairs are one stage, "sweep repairs 1", after the per-type stage: `isCtxErr err` (with
  `parseProposeCtxErr`), `startTimeOk`, `Handle`'s premises, a startup premise `envVerifyOff`, the
  registered k8s features, and a constructor-given `zapLoggerOk` with a write-once `CheckedEntry`;
- `context.ErrAny` and `context.Err` are derivable from Perennial's `isContext` (branch
  `sweep-errany-derive`, `591dfb57f2`), so the two axioms are removed now, as a small stage of
  their own.

## Soundness bug: grpc's message models are a parameter of its axioms (found 2026-11-07; FIXED: per-type stage A's registered models, 2026-11-10, and stage B's paired server axioms with the model-param gate, lean `51e51adb99` 2026-11-12)

Four axioms quantify over a record whose fields are a message type's trusted wire model:

- `grpc.serve` and `grpc.ClientConn.Invoke.wp_proof`, over `ProtoMsg` (`InvGrpc.lean:78`);
- `grpc.serveStream` and `grpc.ClientConn.NewStream.wp_proof`, over `StreamMsg`
  (`InvGrpcStream.lean:101`).

Nothing ties a record to its Go type, or the server's `send` to the client's `recv`. So a program
that runs its own server and client can pick a reply model with `recv := False`. The client is then
proved never to receive a reply that grpc-go delivers.

- Unary calls: `if conn.Invoke(...) == nil { panic("") }` is proved safe (branch
  `axiom/protomsg`, `8d7ff9b9b4`).
- Streams: the same with `RecvMsg` (branch `axiom/streammsg`, `f285e9d4aa`).

Neither is a closed `False`: each needs the server and connection resources.

**59 exported results rest on these axioms, among them all 17 `*_safe`.** They include every
result that rests on `pbEnc_ok`, and 24 more (clientv3's KV triples, the `*_served` results). They
are not trustworthy until the fix lands. The list is in `notes/grpc-msg-models.md`, the report in
`notes/axiom-review/grpc-msg.md`.

The fix joins the per-type stage of "Soundness bug: `pbEnc_ok` is inconsistent": fixed instances of
the message models, satisfiable `recv`/`send`/`wireLen`, and the gate covering `ProtoMsg` and
`StreamMsg`. The sweep's other record-quantified axioms are cleared in
`notes/axiom-review/model-param-sweep.md`.

## Soundness bug: `pbEnc_ok` is inconsistent (found 2026-11-07; FIXED by per-type stage A, lean `de9c19e020` 2026-11-10: `pbEnc_ok` deleted from the trust base)

The trust-boundary axiom `pbEnc_ok` (`Proof/google_golang_org/protobuf/proto/InvProto.lean:81`)
is quantified over any `PbType`, a record whose fields are the trusted model of a message type.
Its only premise is the record's own `ro`. So a caller-built record with `ro := True`,
`marshals := True` and `wire := False` makes the axiom prove `⌜False⌝`. Two records of one Go type
that disagree on `wire` do too, since `pbEnc` depends only on the Go type and the address. At
`Iris.BundledGFunctors.default` it is a **closed `False`**: `pbEnc_ok_closed_false`, branch
`axiom/pbenc-inconsistent`, `f238daef0c`, whose `#print axioms` is Lean's three plus `pbEnc_ok`.

**Every result whose `#print axioms` lists `pbEnc_ok` is vacuous until the fix lands.** That is 40
of the 881 exported results, among them all 17 `*_safe`, so every closed result through the server.
The list is in `notes/pbenc-ok-inconsistent.md`. The `proto.*Pb` specs share the shape and are refuted too, as a
contradiction with Go (branch `axiom/pbtype-specs`, `0f1f10d1d1`: `if proto.Unmarshal([]byte{0xff},
&Entry{}) != nil { panic }` proved safe); they join the fix.

The fix (the user's decision via etcd-grove-82, 2026-11-07) is its own stage, ahead of the rest of
the sweep:

- the axioms at the concrete trusted instances only (`pbMessage`, `pbEntry`, ...);
- each wire model a fixed definition, with a satisfiability lemma;
- a fail-closed gate against axioms quantified over a user-buildable model record;
- an attack on the restated axioms before the Freeze.

Report: `notes/axiom-review/pbenc.md`.

## Soundness bugs: `walDirsAbsent`'s wording is false of every run; zap's `Check`/`Write` at `PanicLevel` (found 2026-11-07, etcd-grove-82's review of the sweep repairs 1 Scope; zap's fixed by R1-2, `walDirsAbsent` by R1-4a's `dataDirsAbsent`)

**`walDirsAbsent` (`Proof/runtime/Start.lean:86`).** Its docstring says that no WAL exists in a
directory of `Ds` at start, and also that "no code of `e` whose behaviour this repository does not
verify, nor another process, creates one there". The second clause is false of every run that starts
a member. The WAL, `snap`, `storage.Release`, `purgeFile` and bbolt are names-only code: code this
repository does not verify, specified only by trust-boundary axioms. They are exactly what creates,
writes and removes the files there, starting with `wal.Create` in `bootstrapNewWAL`. So the hypothesis
`HDs` (`walDirsAbsent e Ds`) is false, and every closed theorem that takes it **holds vacuously until
the repair lands**. The affected theorems, with their `*_adequate`, are the same 18 as in the
`bootstrapContract` section below:
- `etcd_{putget,putget3,compacted,compactwatch,lease,leasecatchup,leaseexpiry,leasegrant,partition,partition_watch,txnlin,watch,cache}_safe`;
- `k8s_compactor{,_partition}_safe` and `k8s_etcd3{,_cluster,_partition}_safe`.

No conclusion is known wrong: the examples' runs use fresh, distinct directories that no other process
touches. The repair is sweep repairs 1's R1-4a, `dataDirsAbsent`. Its clause (3) forbids every open,
write, lock, link and chmod by another process or by unstated code. It makes an explicit exception for
the operations whose trust-boundary specs state their effects. Its clause (1) is stated semantically:
lexically under the directory after `filepath.Clean`, no `..` escape, no other alias, and the same
directory for the whole run.
**Fixed by R1-4a** (2026-11-07): `dataDirsAbsent e Ds` over data directories, with the Scope's four
clauses, and the token `dataDirFresh` (`notes/decisions.md`, "`dataDirsAbsent`: the data directories, ...").

**zap's `Logger.Check` and `CheckedEntry.Write`** (`Spec/go_uber_org/zap/Logger__Check.lean`,
`Spec/go_uber_org/zap/zapcore/CheckedEntry__Write.lean`). `Check` takes any level, and `Write` returns
for any non-null entry. At `PanicLevel`, `Check` adds a `WriteThenPanic` hook even on `zap.NewNop()`, and
at `DPanicLevel` on a development logger too, so `Write` then panics. Checked in Go: `zap.NewNop().Check(PanicLevel, "x")`
is non-nil, and its `Write` panics with "x". This is independent of batch 1's zero-logger and
double-`Write` findings (`notes/axiom-review/zap-zero.md`), and `zapLoggerOk` alone does not fix it.
Both axioms are used only by `auth.authStore.Authenticate` (at non-panic levels), so the results whose
trust base lists them rest on a false axiom until the repair lands. The repair is sweep repairs 1's
R1-2: `Check` restricted to non-panic levels, and `Write` to match. **Fixed by R1-2** (2026-11-07): `Check`
takes `lvl = #(w : w8)` with `sint.Z w < 3` and gives `zapcore.zapEntry`, which `Write` consumes
(`notes/decisions.md`, "zap's logger vocabulary, `Check` at levels below `DPanicLevel`, ...").

## Soundness bug: `bootstrapContract` covers a zero logger (found 2026-11-07, sweep repairs 1's Scope; fixed by R1-2's L4)

**What is false.** `bootstrapContract` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvBoot.lean:503`)
is a premise of `NewServer.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean:249`), and
every closed theorem that starts a server takes it in its `Hprem`. It covers every configuration with
`cfg.Logger' ≠ null` (`bootCfgOk`, `InvBoot.lean:240`). That includes a zero `&zap.Logger{}`, which is
non-null but has a nil core. Go's `bootstrap` logs through `cfg.Logger` from its first line, and on a
zero logger it panics there (zap `logger.go:331`). So `bootstrapContract`'s post, `bootOk`, is false at
such a configuration, as is raft's `isLogger lok` for `NewRaftLoggerZap(cfg.Logger)` (`InvBoot.lean:283`).
The hypothesis `Hprem` is therefore false of Go, and each closed theorem that takes it **holds vacuously
until L4 lands**, as with `pbEnc_ok`. No conclusion is wrong: all 20 call sites in the examples pass
`zap.NewNop()`.

**Affected closed theorems** (every `*_safe` whose module imports `NewServer.spec`, from
`etc/importers.py`), with their `*_adequate`:
- `etcd_putget_safe`, `etcd_putget3_safe`, `etcd_compacted_safe`, `etcd_compactwatch_safe`;
- `etcd_lease_safe`, `etcd_leasecatchup_safe`, `etcd_leaseexpiry_safe`, `etcd_leasegrant_safe`;
- `etcd_partition_safe`, `etcd_partition_watch_safe`, `etcd_txnlin_safe`, `etcd_watch_safe`,
  `etcd_cache_safe`;
- `k8s_compactor_safe`, `k8s_compactor_partition_safe`, `k8s_etcd3_safe`, `k8s_etcd3_cluster_safe`,
  `k8s_etcd3_partition_safe`.

The exported triples that take it, `authkv_Main`, `authkv_startServer` and restart's `Run`, are
affected the same way. The raft-only results (`raft_kv*_porcupine_safe`, `kv_porcupine_safe`,
`goose_prophkv_safe`, `rtHeld_safe`, `rtRange_safe`, `rv0_safe`) do not take it.

**Fix (L4 of sweep repairs 1, agreed by etcd-grove-82, 2026-11-07).** The logger conjunct moves out of
`bootCfgOk` and into the contract's precondition, as `zapLoggerOk cfg.Logger'`. The new predicate is
given by `zap.NewNop`'s spec. This weakens `Hprem`, so the closed theorems get stronger, not narrower. **Done in R1-2** (2026-11-07);
the raft node's and the snapshotter's loggers in `bootOk` follow in LG-2/LG-4.

## Soundness bug: `bbolt.DB.Begin_kv`'s read transactions take an unpaid reader slot (found 2026-11-06; fixed 2026-11-06 by begin-tok, tag `begin-tok-frozen`)

The trust-boundary axioms `bbolt.DB.Begin_kv.wp_proof` (with `Open_kv`, `DB.Close_kv`,
`Tx.Rollback_kv`, `Proof/go_etcd_io/bbolt/`) are false of Go: each read transaction holds one of
`db.mmaplock`'s reader slots (`db.go:875`, released at `:951`), but the axioms charge nothing for it
(the opaque `ownDB`/`txLive`, `InvBbolt.lean:92`), while bbolt's own proved `DB.Begin.spec` takes a
`threadTok` for it. The counterexample (`notes/axiom-review/backend-snapshot-begin.md`; branch
`axiom/backend-snapshot-begin`, `f37d8ce925`, not on `lean`): one goroutine opens `2 ^ 30` read
transactions without closing them, another calls `db.Close()`, then one `Rollback`; Go dies with
`fatal error: sync: RUnlock of unlocked RWMutex` (264 s, under 1 MB), while the triple that it
returns is proved from the four axioms with no `sorry`. Two goroutines suffice: the axiom is false at
any thread bound. `backend.backend.Snapshot.wp_proof` has the same gap (a reader per open snapshot,
no token); stuck in Go (each open snapshot keeps a goroutine, about 4 TiB at `2 ^ 30`).

**Reach: 99 roots rest on `Begin_kv`, 69 on `Snapshot`** (`etc/tcb-report.py --roots`), among them
every closed result through the server (`etcd_*_safe`, `k8s_*_safe`, `authkv_Main`) and mvcc's.
**None is known false of Go:** in the verified code every read transaction and every snapshot is
held by a live goroutine and closed by it, and the closed theorems run at most `2 ^ 28` threads, far
below the `2 ^ 30` outstanding readers the fatal needs (no smaller count reaches it: the review's
attack 4). But that argument is outside the logic: until the fix those results rest on a false
axiom. The fix (the user's decision via etcd-grove-82, 2026-11-06, D1 of
`notes/bbolt-spec-decisions.md`): a read transaction is `DB.Begin.spec`'s, or `Begin_kv`'s read half
takes a `threadTok` held by the transaction and returned by `Rollback_kv`; `backend.Snapshot` takes
one until `snapshot.Close`; `bboltrd` must no longer verify.

## Soundness bug: `status.FromError` treats an error's description as fixed (found 2026-11-06; fixed 2026-11-06 by fromerror-stable, landed as lean `4d68f3c887`)

**What is false.** The trust-boundary axiom `status.FromError.wp_proof`
(`Spec/google_golang_org/grpc/status/FromError.lean`, D29, 2026-10-21) says that `s.Message()`
returns `errDesc err` and, for an error that is not a status error, that every `Error()` call
returns it. `errDesc` is an opaque function of the error value. Its premise `statusErrOk err`
asks only that `Error()` returns some string (`errorStringSpec`), and a leaf error whose `Error()`
reads mutable state meets that. Go's `FromError` calls `err.Error()` on each call
(grpc v1.84 `status/status.go:126`), so two calls on one value can give two descriptions.
- `statusCode` has the same flaw, through a `GRPCStatus()` that reads state.
- So does the `errors.Is`-on-leaf axiom ("equal errors have equal descriptions").

**The counterexample.** `examples/axiomcx/flipdesc`, branch `axiom/invoker-filled` (`f7bc4fb7e4`),
report `notes/axiom-review/invoker-filled.md` there.
- In Go, `Main` panics.
- In Lean, `Main.wp_axioms` proves that it does not, from `status.FromError.wp_proof` alone, with
  no `sorry`.
- At the gRPC level, a handler checks a description that is not a handler's, flips the error and
  returns it. The server's `FromError` (`server.go:1461`) sends `compactedDesc`, and the client's
  attempt contract `grpcInvokerOk` would hand out the caller's `Ψe` for it. On `lean`,
  `handlerDescs = []`, so that use is vacuous. 7c-2 part 2 fills it, and its Freeze is void until
  this is fixed.

**What it reaches.** Every result that uses the axiom, 15 proof files, through `rpctypes.Error`/
`ErrorDesc`, the client's `ContextError`, leasing's `acquire`, `togRPCError` and the
`grpcErrMapOk` description facts.
- The closed theorems are not known to be false: every error that reaches `FromError` on the
  verified paths has a fixed `Error()`. Those are `*errors.errorString` (its `s` is persistent,
  `↦□`), `*status.Error`, `rpctypes.EtcdError`, `*fmt.wrapError`, the context errors, bcrypt's
  and grpc's own errors.
- But that is an argument, not a proof: the axiom lets a proof conclude it for any error.

**Fix (decided by the user, 2026-11-06, via etcd-grove-82: option (b), a stage of its own, first;
built on branch `fromerror-stable`, landed as lean `4d68f3c887`).**
- `statusErrOk` asks for a stable `Error()`: `∃ m, errorMsgIs e m`, a new predicate.
  `errorStringSpec` stays "some string" for the printing paths.
- `grpcErrMethodsOk` asks for:
  - a stable `GRPCStatus()`: one fixed `*Status`;
  - an `Is` that answers `true` only for an equal description.
- `FromError.spec` gives `⌜errDesc err = m⌝` for any `m` that `Error()` stably returns.
- The same stable form is used by:
  - the server's `errMsgOk`, and so `ContextReadErrs`;
  - auth's and lease's error variables;
  - bcrypt's error;
  - `fmt.modelErrIs`.
- A second flaw turned up while drafting the fix: an `Is` that always answers `true` refuted
  `errors.IsStatusErr` even with a constant `Error()` (`MainIs`, branch `axiom/is-desc`
  `1ae8b405e4`, `notes/axiom-review/is-desc.md` there). The `Is` clause above fixes it.
- Both counterexamples replayed onto the fix fail to verify.
- New gate: `etc/errdesc-check.py`.
- The trust base is unchanged (817 axioms, 4 `sorry`s), and so is the closed theorems' text.
- 7c-2 part 2 rebases onto the fix after the Freeze.

`notes/decisions.md`, "`status.FromError`: an error's description from a stable `Error()`", "As built".

## Soundness bug: `fmt.Errorf` with `%w` (since 2026-10-12; found 2026-11-06; fixed 2026-11-06 by errorf-wrap, tag `errorf-wrap-frozen`)

The read path's and the Txn path's error facts for a cancelled context are false of Go. Since
unit 3b (2026-10-12), `mvcc.wp_Errorf_errorfIs` has stepped into Perennial's model of `fmt.Errorf`,
which is `errors.New(format)` and does not model `%w`, for the two `%w` calls whose errors reach the
gRPC layer:
- `rangeKeys`' `fmt.Errorf("rangeKeys: context cancelled: %w", ctx.Err())` (`kvstore_txn.go:121`);
- `executeTxn`'s three (`txn.go:162, 174, 182`).

From the model the proofs learn that the error is a leaf `*errors.errorString` and that
`errors.Is(err, context.Canceled)` is false. Through `applyErrIs_errorf` (`InvRead.lean:362`) that
reaches `EtcdServer.Range`'s and `Txn`'s error posts. Since k8s etcd3 7c-2 part 1, it also reaches
`statusErrOk`, and with it `togRPCError`'s post and the handler contracts. In Go the error is a
`*fmt.wrapError` (not a leaf; `errors.Is` sees `Canceled`; `togRPCError` passes it through).

The rule now (`notes/decisions.md`, "`fmt.Errorf` with `%w`: no fact from the model", which
supersedes the 2026-10-13 entry): no fact from the model for a `%w` format. A faithful,
attacked spec of `%w` replaces it, and the handler contract is restated for a
context-wrapping error.

**Exposure: no closed theorem's statement is false of Go** (etcd-grove-56's trace, accepted by
etcd-grove-82, 2026-11-06). The false facts reach only the premise of the `Serve`/prometheus
axioms (`grpcHandlerOk`/`grpcMethodOk`/`srvInterceptorOk`'s `statusErrOk err`), whose conclusion
holds of Go for this error: the probe `examples/axiomcx/wrapctx` (branch `axiom/hs6-wrapctx`,
6b02b4180b) serves the wrapped error through grpc's server and grpc-prometheus without a panic,
the client receiving `Canceled`/`DeadlineExceeded` with the full message. And `handlerDescs` is
empty, so no client-side fact (`Ψe`) rests on the error's description. Caveat: a structural argument plus a
probe, not a trace of each closed theorem. The exposure becomes real when 7c-2 part 2 fills
`handlerDescs`; its Freeze package carries a per-theorem trace. Decided by
etcd-grove-82 under the user's delegation (user offline, pending the user's review). The general
fix is Perennial's (`notes/perennial-changes.md`).

## Current summary (2026-10-23, at `lean` `6511e2f660`)

### Pins

- **Perennial** `c14cca87ac0f7edad2d2b7f36232fc1bfb8e5d15` (Perennial's `lean` with mit-pdos/perennial#654 and #666, 2026-11-22: IEEE 754 float semantics, a float operation steps relationally (`wp_float64_<op>`), a float constant rounding to zero is +0; before it, `d648cfe22`; before it, `c8e356cb1` (Perennial's `lean`, 2026-11-21: `lean` with stdlib2's strconv/io/bytes translations, the nil-map branch merged in, and goose naming `rune` in its basic-type tables (`1a1bb0633`, `fmt.readRune` regenerated); before it, `1b144292b` (2026-11-20, branch `robust-threads`: `DistCrashNstepsBelow`, the thread bound along a distributed execution, in `DistLang.lean`); before it, `79517dbdf`, branch `fmt-model`: `fmt`'s models call the arguments' `Error()`/`String()`, `%p` without reading memory, `Errorf` formats and wraps `%w`; with `090fdac23`'s `reflect.Type`, `e9988b5cd`'s stdlib translations and `15145e014`'s nil-map delete/clear; before it, `0b791a28f`, branch `nil-map-etcd-grove-20261120` (PR #645 on the previous pin `c44b74871`, 2026-11-19, branch `tracecheck-thread-bound`: `goose_adequacy_below`, adequacy with the thread bound along the execution, `AdequacyAlong.lean`; before it, `3afd77e35`, 2026-11-19, branch `pin-bump/2026-11-19`: `wp_auto`'s free-variable checks over shared subterms, `solve_pkg_init` memoized, `time.Now` proved over `runtimeNow`'s model, the SHA-256 extension; before it, `f551a1b46`, 2026-11-18, branch `worktree-perennial-opaque-bump`: goose emits `opaque`, not `axiom`, for untranslated declarations; before it, `6d365ee1a`; before it, `b3e996d84`, 2026-11-03, branch `worktree-bbolt-v2`: goose's 16-bit `x++`, which bbolt needs, the monotone package-initialization map, `context`'s `isCtxErr`, `os`'s initializers; before it, `c4a24e323`: `errors.Is` over relations for the methods, deterministic for exact ones, 2026-11-01; before it, `2130bdb99`; before it, `d62b13ac1`: `fmt.Sprintf`'s `%x` of an
  integer and named integer types without formatting methods, section "Perennial pin `d62b13ac1`";
  before it, `6da88b280`: `wp_slice_literal_nonnull`;
  integers and floats as little-endian bytes, integer atomics as byte atomics, plain types with
  gc layout, a bounded heap, unsafe conversions; before it, `ad74ee4f6`: uniform function
  results, range over functions and over strings, extensions named in the syntax; goose's `defer`
  and `go` passing a call's arguments by parameter, `min`/`max` at go/types' type, a generic
  type's method set in its own type parameters; `lakefile.toml`, `lake-manifest.json`; section
  "Perennial pin `6da88b280`"); the pin
  follows Perennial's `lean` (section "Perennial: the pin follows `lean`" below; CLAUDE.md,
  "Changes to Perennial").
- **Go projects** (`etc/goose.py`, `PROJECTS`):
  - `bbolt` (2026-11-03): `upamanyus/bbolt` `3207bacf270d8eb83155f226ebfc864c2cbef6b2`, branch
    `goose-lean` (v1.5.0 with the forms of Perennial's byte memory, the #1311 fix, a crash-safe `init`),
    with bodies; `notes/bbolt-v2-infra.md`. Every project translates against this repository's `os`.
  - `raft`: `upamanyus/etcd` `c8217eb91ae5948182c1035ff0464b1e54b8f1d0`, branch
    `raft37-goose-lean-a1` (raft v3.7.0 `b867cf13` plus the single-voter read-index fix and the
    probe-to-replicate fix at `pr.Next == pr.Match+1`).
  - `etcd`: `upamanyus/etcd` `7cf3644ecf7cca97b65b34369b12aba368f98edb`, branch
    `goose-lean-watchcfg` (since 2026-11-01, J8a-3: `NewWatchServer` keeps the adjusted progress
    interval local; `etc/goose.py`'s comment has the branches between); until then
    `bc9c3868ced67e518fb2fecba44ce0fa70b7303b`, branch `goose-lean-getproph2`: `goose-lean`'s `188113160` (upstream main of 2026-10, the commits that
    make it translatable, and the bug fixes `etc/goose.py`'s comment lists, each with its `issues/`
    file; the latest two, `8fd98af04` and `188113160`, are "D22 fork fixes" below) plus the
    prophetic `kubernetes.Client.Get` (D30n, verification only; `goose-lean-getproph`'s `942601555`
    cherry-picked, 2026-10-23). Not yet on `goose-lean`.
  - `raft-witness`: `upamanyus/etcd` `99cb9e2d98d40d423aa7e7ec1f12f0877a45570e`, branch
    `raft-witness-goose-lean` (etcd-io/raft#168 rebased onto the `raft` pin, with fixes;
    translated into `RaftWitness/`).
  - In this repository (no rev): `kv`, `common` (the examples' shared start and watch workload,
    D33), `putget`, `putget3`, `linkvtxn`, `linkv3p`, `watchkv`, `cachekv`,
    `lintest` (`examples/`), `kvwitness` (`examples/raft/kvwitness`,
    translated into `RaftWitness/`), `porcupine` and `bridge` (`third_party/`). Go modules: one for
    the examples (`examples/go.mod`: every example but kvwitness and k8setcd3, and `common`; not the lintest driver), whose replaces of
    etcd and raft `etc/goose.py --check` compares with the pins; kvwitness's (the witness raft),
    k8setcd3's (it requires `k8s.io/apiserver`; also checked against the pins), lintest's,
    porcupine's and bridge's of their own (D33).
  - `k8s-apiserver`: `examples/k8s/etcd3` (no rev): the Kubernetes etcd3 store
    (`k8s.io/apiserver` at the driver's `go.mod` pseudo-version) and the driver.

### Trust base

- **#84 token binding (2026-12-15).** The original auth-on table indexed the requested log,
  which omits filler entries. The corrected table uses the physical committed log
  (`tokCmtV Γ.cl`), tied to the serving member in `ServeDist.lean`.
  `etcd_safe_nocrash` and the Kubernetes proof still use the corrected `Serve_dist.wp_proof`
  axiom. `etcd_safe` uses the proved service. See `notes/axiom-review/serve-dist-auth-binding.md`.
- `etc/tcb-baseline.txt`: **717 axioms** (2026-10-26: three gone, `EtcdServer.compactRaftLog`,
  `IsLearner`, `IsMemberExist`, proved; "The server's compaction and membership checks proved" in
  `notes/decisions.md`), on what follows: **712 axioms, 4 `sorry`s** (2026-10-25, rafthttp stage 7 on branch `rafthttp-snap`, the snapshot stream: four gone, the sender's and the handler's (`Transport.SendSnapshot`, `newSnapshotSender`, `snapshotSender.stop`, `newSnapshotHandler`, all proved, with `snapshotHandler.ServeHTTP`); 21 new: the user's choices `http.respReadAny_of_ok`, `http.ReadAll_any_ok`, `rafthttp.netErrNotRemoved_ok` (7d) and `fmt.SprintfArgs` (7e), the D42 boundary's `http.bodyStreamRead_ok` and `http.ReadFull_stream_ok`, `io.MultiReader`, `(*time.Duration).String`, the ten snapshot metrics'/timeout's/`errMemberNotFound`'s `_init` facts, and D22's `snap.Message.fields`, `snap.Message.CloseWithError` and `snap.Snapshotter.SaveDBFrom`, settled by the user for the D22 owner; `notes/rafthttp-plan.md`, "Stage 7") on 695 (2026-10-25, the pin at Perennial `24bef275e`: raft's `strconv.opaqueInitsOk` gone; 696 since 2026-10-24, the merge of `rafthttp-plan`: rafthttp linked, stage 6f, its 87 boundary items reached, accepted at stages 1 to 6e; eight gone: the transport's five names-only axioms (`Start`, `AddPeer`, `AddRemote`, `CutPeer`, `MendPeer`), `net.http.Serve` (now `http.Serve_ok`), `EtcdServer.RaftHandler` (proved), `path.Join` (`path` translated with its bodies; k8s's `Join(["/", p])` derived, `Proof/path/CleanAbs.lean`)) on 617: S4b's removal of S3's `auth.hasRootRole.wp_proof`
  (2026-10-24, proved over Perennial's `sort.SearchStrings`) on 618: S5's two (2026-10-24: `zap.Logger.Check.wp_proof`,
  `zapcore.CheckedEntry.Write.wp_proof`, logging; "S5 of the auth plan, in part" in
  `notes/decisions.md`) on 616: S4's two (2026-10-24: `auth.authStore.selectPassword.wp_proof`,
  bcrypt and base64, and `zap.Strings.wp_proof`; "S4 of the auth plan" in `notes/decisions.md`) on
  614 (615 until restore R5f): 613 since k8s-etcd3's merge, plus S1's two
  `proto.UnmarshalUser.wp_proof`/`proto.UnmarshalRole.wp_proof` (2026-10-23, "The auth backend's
  read side (S1)" below); S2's three bytes-affine interval tree facts
  `adt.intervalTree.wp_Insert_bytes`/`wp_Intersects_bytes`/`wp_Contains_bytes` (2026-10-23, "The
  permission cache (S2)" below) were axioms until S2b made them theorems (2026-10-24, the tree's
  proof generic in the key representation; `notes/decisions.md`, "S2b of the auth plan"); the 613 (2026-10-23: the
  Kubernetes etcd3 store's and its driver's trust-boundary and initializer axioms; the marked
  `sorry`s `k8setcd3.revRoom`, `k8setcd3.clientErr_other` (proved 2026-10-26, D37b),
  `k8setcd3.client_ctx_field` and `kubernetes.kvIs_ne_null`, "Kubernetes' etcd3 storage backend"
  below). Before: 538 axioms, 0
  `sorry`s (sorry-free since 2026-10-22, "`kvHasher`
  translated: no sorry left" below; 537 since "The FIFO scheduler proved" and v2stats's `NewLeaderStats`;
  538 with `mvcc.store.Restore.wp_proof`, "D22 receiver epochs, S6"; 539 with
  `v3alarm.AlarmStore.restore.wp_proof`, S7c; 538 since `context.WithTimeoutBackground.wp_proof`
  is a theorem, 2026-10-23, the client-timeouts plan's T3). Restore R4 option 1
  (2026-10-23) left the count as it was: `mvcc.store.restore.wp_proof` a theorem,
  `mvcc.kbNoCmp_metaNone` added. Restore R5f (2026-10-24): 614, `mvcc.store.Restore.wp_proof` a
  theorem.
- Collections (`etc/tcb-collections/*.txt`; the counts are each file's `axiom` lines;
  has no `sorry` line):
  | collection | axioms | what |
  |---|---|---|
  | `adt` | 0 | etcd's interval tree (`pkg/v3/adt`) |
  | `apply` | 31 | the server's apply package |
  | `backend` | 84 | etcd's backend (`server/v3/storage/backend`), bbolt's boundary |
  | `btree` | 0 | the cache's B-tree (k8s fork of google/btree) |
  | `cache` | 7 | etcd's `cache` package (but `cache_end_to_end_client`) |
  | `cache-client` | 87 | the cache over etcd's client and server (`cache_end_to_end_client`) |
  | `cachekv` | 547 | `cachekv`'s closed theorem `etcd_cache_safe` |
  | `client` | 109 | the client's KV path over gRPC (`client/v3/Link.lean`) |
  | `concurrency` | 7 | `client/v3/concurrency` |
  | `k8s` | 75 | the Kubernetes etcd3 store and its kubernetes client (`--k8s`, `--k8s-etcd3` Links) |
  | `kv` | 18 | the key-value store example (`raft_kv_porcupine_safe`) |
  | `lease` | 24 | the client's lessor (`client/v3/lease.go`) |
  | `lease-served` | 65 | the Lease service's unary path from the gRPC handlers |
  | `leasing` | 3 | `client/v3/leasing` |
  | `linkv3p` | 565 | `etcd_partition_safe` and `etcd_partition_watch_safe` |
  | `linkvtxn` | 529 | `etcd_txnlin_safe` |
  | `mvcc` | 34 | mvcc's KV core |
  | `mvcc-compaction` | 21 | mvcc's compaction |
  | `putget` | 528 | `etcd_putget_safe` |
  | `putget3` | 544 | `etcd_putget3_safe` |
  | `raft` | 13 | raft (`Proof/go_etcd_io/raft/v3/Link.lean`, `Results.lean`) |
  | `raft-witness` | 19 | the witness part (`RaftWitness/`: raft and kvwitness) |
  | `read` | 9 | the server's linearizable read loop |
  | `recipes` | 35 | `client/v3/experimental/recipes` |
  | `server` | 256 | etcd's server (`etcdserver/Link.lean`; 187 with the auth backend's `proto.Unmarshal` on `authpb.User`/`Role`, 190 with the permission cache's bytes-affine tree facts, 2026-10-23) |
  | `server-raft` | 7 | the server's raft wrapper (`raft.go`) |
  | `slice` | 55 | the vertical slice, client to server |
  | `snapshot` | 42 | the snapshot path (track T-S, D22) |
  | `txn` | 22 | the server's txn package |
  | `v3rpc` | 98 | the gRPC KV service |
  | `watch` | 60 | the gRPC watch service over mvcc's watch stream |
  | `watchkv` | 544 | `etcd_watch_safe` |

  `#print axioms` of a closed theorem counts more (Lean's three, the generated declarations of
  untranslated types and values, Perennial's trusted specs): `raft_kv_porcupine_safe` 342 (section
  "D22 S-r carried out (proof)" below), `etcd_txnlin_safe` 3116 ("linkv-txn stage G" below).

### The closed theorems

Each is about every real execution of a Go program (its package initialization, then `Main`)
from a fresh state with one thread: no thread is stuck, none ended in a panic (so the program's
own check never failed), and the main thread's result, if any, is as stated. The statements and
`#print axioms` are in each `Results.lean`, whose header says more.

- **`raft_kv_porcupine_safe`** (`Proof/github_com/mit_pdos/etcd_grove/examples/raft/kv/Results.lean`, from
  `AdequacyLinked.lean`'s `raft_kv_adequate`): `examples/raft/kv` -- three raft nodes of a replicated
  key-value store (snapshots and catch-up by `MsgSnap` live since D22 S-r), 4 clients of 25
  random `Put`/`Get`/`Append` on random replicas, porcupine's check -- returns `#()`: porcupine
  always answers `Ok`. Premises: `n < 2^63` steps, the package assumptions, `log.NewModel`. Raft only (no etcd server).
- **`counter_adequate`** (`examples/lib/lintest/counter/Adequacy.lean`; its `Results.lean` restates
  `wp_CheckCounterClock`): porcupine's translated checker accepts the traces of a counter (1 to 8
  clients of 1 to 32 random operations, since 2026-11-25); `n < 2^63`.
- **`logkv_adequate`** (`examples/lib/lintest/logkv/Adequacy.lean`, 2026-10-28): the same for a
  register whose writes go through a log applied by an apply goroutine (`Put` linearizes in the
  apply goroutine: helping through the lock invariant, `notes/logkv-eval.md`); `n < 2^63`.
- **porcupine's `Check*`** (`Proof/github_com/anishathalye/porcupine/Link.lean`, the exported
  `porcupine.wp_CheckOperations*`; 2026-11-02): sound and complete. `CheckOperations` answers
  `true` iff the history is linearizable; `CheckOperationsTimeout`/`Verbose` answer `Ok` only on a
  linearizable history, `Illegal` only on one that is not, `Unknown` only with a timeout. Partial
  correctness (no termination). Premise `⌜HistOk ops⌝`, in the precondition (2026-11-03). PR #46
  upstream (unmerged) decides a stricter property; its own proof is the part `PorcupineDag/`
  ("Porcupine PR #46" below; `notes/decisions.md`, "Porcupine: sound and complete").
Retired at the net swap (2026-11-22, the user's decision; branch `net-swap`, `notes/etcd-dist-plan.md` §9, "D2's
`net` half"; the last `lean` commit where they are proved is tagged `single-process-final`): **`etcd_safe`**/`etcd_robust`
(`examples/etcd/all`), **`k8s_safe`**/`k8s_robust` (`examples/k8s/all`) and **`etcd_leaseexpiryN_safe`**/`_robust`,
single-process theorems over the names-only `net`: with `net` the part `Net/`'s, a program that listens runs over
the net extension, and they are not adapted. Their names go to the distributed theorems (Upamanyu, #24): the
draft `examples/etcd/dist` statement, until now `etcd_dist_safe`, is `etcd_safe`/`etcd_robust.spec`. No other closed theorem
on `lean` runs a program that listens: `etcd_putget_safe`, `etcd_putget3_safe`, `etcd_putgetN_safe` (and the other
per-driver theorems below) were already retired on 2026-11-21 (their `Results.lean` keep only the `Main` triples);
the remaining closed theorems (raft's kv examples, lintest's, mvcc's, osfs's, prophkv, k8s/authz) import no `net`. Their drivers' per-function proofs
(`Main`, `MainLinked`, `Init`), the generic machinery, the Go drivers and their tests stay.
Retired (2026-11-21, the user's decision D2, stage E4 of `notes/etcd-unified-scope.md`), subsumed by `etcd_safe`:
`etcd_putget_safe`, `etcd_putget3_safe`, `etcd_putgetN_safe`, `etcd_txnlin_safe`, `etcd_partition_safe`,
`etcd_partition_watch_safe`, `etcd_compacted_safe`, `etcd_watch_safe`, `etcd_auth_safe`, `etcd_auth3_safe`,
`etcd_lease_safe`, `etcd_leasegrant_safe`, `etcd_leaseexpiry_safe`, `etcd_restart3_safe`, and the composed drivers'
own `etcd_{authN,authlease,leaseN,restartN,txnlinfaultsN,cache,compactwatch,leasecatchup,restart1}_safe` (with their
`_adequate`/`_robust` forms; §1.3 of the scope says what each loses). The drivers' function triples (`*_Main` in each
`Results.lean`) stay.
- **The witness part**
  (`RaftWitness/Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvwitness/Results.lean`):
  `raft_kv_porcupine_safe` (the kv example on the witness raft) and **`raft_kvwitness_porcupine_safe`**
  (`MainWitness`: two voters and an in-process witness, raft's static mode); kv's premises.
  `RaftWitness/Proof/go_etcd_io/raft/v3/Results.lean` restates no theorem (`#print axioms` of
  the linked results).

Retired (2026-10-22, `notes/decisions.md` D34): **`linkv_safe`** (`examples/linkv`: one member,
`lintest.Run` of random Puts and Gets against a values-only key-value model) and **`linkv3_safe`**
(`examples/linkv3`: linkv's workload over three members, a client to the first), subsumed by
`etcd_txnlin_safe` (Puts, Gets, Deletes, Txns against etcd's KV model, on the same axioms) and
`etcd_partition_safe` (three members, every client of every member, any partition schedule). Their
sections are in `notes/status-history.md` ("D20 (c): linked, initialized, closed", "D20: linkv3,
the three-member instance" and their earlier stages); what linkvtxn and linkv3p took from linkv
moved to them (D34).

Raft's own results are `Proof/go_etcd_io/raft/v3/Results.lean` (the model-level safety lemmas no
linked result used were removed on 2026-10-21: "Clean-up: unused declarations removed, ..."
below).

### What is verified

`etc/verified-code.py` (needs an up-to-date `lake build`, and `go`) counts it per project,
package and file: run it for current numbers. The last counts recorded in these notes
(2026-10-23, at `lean` 17fdef90d0, Perennial c25bef57e): raft 264 of 327 functions (3,126 of
3,707 code lines), etcd 1,077 of 3,602 (12,646 of 45,631 lines; 77 assumed, 55 names-only),
raft-witness 291 of 360, kvwitness 44 of 53, kv 43 of 52, porcupine 25 of 45, lintest 8 of 9;
every function of `common` (14), `linkvtxn` (46), `linkv3p` (11), `watchkv` and `cachekv`
(putget's and putget3's `Main`, linked by hand in their `Results.lean`, are not attributed by
the script). Before: raft 260 of 327, etcd 997 of 3,599 (2026-10-16, stage R8b). How much
of the linked code a closed theorem reaches (2026-10-21): "Clean-up: unused declarations
removed, ..., adequacy coverage" below.

### Open work, by track

- **Snapshots (track T-S, D22).** Done: S-0..S-d4, S-f..S-i, S-g/S-h, S-r (snapshots in
  `examples/raft/kv`), the fork fixes, the receiver epochs' S1-S7f and S8a-S8c (S6's `store.Restore`
  axiom proved since restore R5f, 2026-10-24). **J-T (2026-10-27, on `lean`; J4b too, below)**:
  the transport handed over unfrozen (`NewServer`'s pool of every other member, the live right in
  `srvApRes`, the no-remote tokens in `srvTrTok`, the opening flag), `RemoveAllPeers` returning
  four `R`s per peer, W8 (the raft protocol's `X-PeerURLs` the sender's directory URLs; `Handler`
  over the live transport); no closed theorem's statement changed (checked on landing: no
  definition in the statements' closure of the examples' `Results.lean` theorems changed), the
  trust base unchanged but `URLStringAny_ok` restated (`notes/decisions.md`, "D22 J-T"). Landing
  fixes: the snapshot walk's `AddPeer` post (its third part), `NewServer`'s `lgMu` count with J1a's
  stock and J-T's pool, `common.peerURLsDir_httpURL` over the `""` literals; merged over the
  raft-api server port (`ccMembRes` matches `γs.raft.dyn`, its static branch J-T's `trLive`, the
  examples' `StartServer` calls lean's with J-T's directory premise). Open:
  - **S8d of the receiver epochs** (`applySnapshot` past the empty case; S8a-S8c done, section
    "D22 receiver epochs, S8" below): the spec and proof. Done: W1 (`Rm := snapTakenLb`,
    `storage.Release`'s axiom), W5 (`storage.snapOpensOk` with `backend.dbCloseOk`), W6
    (`RaftCluster.Recover`'s axiom; `bootOk`'s persistent `Members()` contract), W7's first part
    (the readers' open shares fixed, `backend.rdOpen`; `store.Restore` returning exactly
    `nReaders - 1` old tokens; user-confirmed). Open, questions for the user (`notes/decisions.md`,
    "D22 S8d, W7 carried out (first part)"): W7's second part (where the old backend's stop channels
    and `bOpen ½` reach `applySnapshot`: every route changes a predicate a closed theorem reaches);
    `RemoveAllPeers` over `trLive` (the membership track's M5 plans its spec and proof); W8 a named
    premise (user-confirmed), S-j1's with the rafthttp track. Since: W7's second part and W8 named
    premises (the user's), `RemoveAllPeers.spec` over `trLive` with its proof a `sorry` for M5;
    the auth store's `Recover` a named premise (the user's (a)); **blocked on two questions**
    (`notes/decisions.md`, "D22 S8d, second pass against the callees"): `RaftCluster.Recover`'s axiom
    ignores `clusterMem` (a gap in a trusted statement, no proof uses it yet) and `lessor.Recover`'s
    wants `leaseOwn γl []`. Both restated (the user's (a)). **Since 2026-10-26**: `specSnap` stated
    and proved from `applySnapshot_walk` (the whole code, proved) and `srvSnapApplied_of_walk` (the
    post's assembly, its seven steps listed in `notes/snapshot-s8-plan.md`, "S8d, where it
    stopped"); not linked (linking adds the cache's assumptions to `applyAll_model` and the run
    results: ok for now, the user's; the linking is S-j1's; `notes/decisions.md`, "D22 S8d: the spec
    stated, the walk proved"). **Phase 1 of the assembly done (2026-10-26)**: the names
    (`SnapApplyNames.lean`, proved) and `srvSnapApplied_of_walk` proved from five step lemmas, each a
    **`sorry`** in a module of its own (`SnapApply{IsServer,Opts,KV,Rest,Closer}.lean`, independent:
    phase 2 proves them in parallel; briefs in their docstrings and `notes/snapshot-s8-plan.md`, "S8d
    phase 1"); `specSnap` gained the named premise `E.authMode = .off`.
  - **J2 (R-loc) done (2026-10-26)**: `RaftNames.reSnapLoc`/`snapLocal`; the node carries its
    pending snapshot's `snapLocal` (`ownRawNode`'s `Hsloc`) from `node.Step` (`netP`,
    `RawNode.Step`'s `"#Hsnap"`) to `readySnapData`; the members' directory maps allocated before
    raft's names (`snapDirs_alloc`), `NewServer.spec` taking `γd` with `snapDir_init`. `Process`
    unchanged (MsgSnap refuted in the no-snapshot mode; L3 adds `γd` to `srvProcOk`). No axiom.
    `notes/decisions.md`, "D22 J2".
  - **Integration 2 (2026-10-27)**: J1a, J6a, J4a and J7b merged with `lean` and landed (the
    resolutions joined both sides; `KVModelRestore` over lean's lease table, J6a's `rn_ready_recvL`
    through raft's sealed `readyP_take`). Trust base unchanged (724 axioms, 4 `sorry`s after lean's, which removed one).
    `notes/decisions.md`, "D22 integration 2".
  - **J6a done (2026-10-26)**: the raft node's payload with a snapshot (`rnApP = rnApN ∨
    rnApSnap`, `rnReadySnap`, `rn_ready_recvL`, `rnApplyTok_recvS`, `updateCommittedIndex` with a
    snapshot), parametric in raft's mode; and J7b's raft part: `readySnapData` states the snapshot's
    id is the last of its committed log (`ownRawNodeReady_loanLast`). Left to J6b/J8a: a two-receive
    `notifyc`. `notes/decisions.md`, "D22 J6a".
  - **J1a done (2026-10-26)**: the snapshot path's construction bundle `srvSnapBoot`
    (`SnapRO.lean`: `srvSnapRO`, the snapshot-taken counter `γt`'s authority, the `E.RD`/`lgMu`
    reader-slot stocks) from `NewServer` through `srvBuilt`, `isServerBuilt` and `isServerRun`;
    `snapDirInv`'s removal fact `srvSnapRm` (J0 item 3); `bootOk`'s `keySized` for every backend and
    the backend hooks; `isRNWal`'s `SaveSnap`/`Sync`; `NewStorage`'s `storageSnap`;
    `NewAuthStore`'s axiom restated with `authRecoverOk`. Not done (false or racy as planned):
    `specSnap`'s `isMetaBackend` family and the whole `s.Cfg` read-only
    (`nonissues/etcd-cfg-watch-progress-interval-race.md`), J8a's to restate. No axiom, no `sorry`.
    `notes/decisions.md`, "D22 J1a".
  - **J8a-4 done (2026-11-01)**: `specSnap`'s `isMetaBackend` premise (false: any names, any
    backend) restated at the open of the snapshot's backend and carried in `bootOk`
    (`"#HmetaSnap"`, the approved `NewServer.spec` premise); `snap_create` applies it, `snapOpenK`
    keeps the result for the walk. Repairs, no statement text changed: the stored term in
    `batchLockInv`/`hookDone` (`⌜mm.2 = γ.m0.2⌝ ∨ wrDone γ`), `wr` a `dghostVar` (`wrOwn`,
    `wrDone`; retired backends' written). Open for 5e: the carrier to `applyAll.specSnap`. No
    axiom, no `sorry`. `notes/decisions.md`, "J8a-4".
  - **J8a-3 done (2026-11-01)**: the whole `s.Cfg` read-only, after the fork's fix of
    `NewWatchServer` (`7cf3644ec`): from `start` on (it writes `SnapshotCount`/`SnapshotCatchUpEntries`),
    `srvSnapRO`'s last conjunct (the rebuild, at its `cfg`) applied to `isServerRun`'s `"#Hsncfg"`
    gives `specSnap`'s `srvCfgAddr s ↦□ cfg'`. `NewWatchServer.spec` (`new_watch_server`) restated,
    approved. No axiom, no `sorry`. `notes/decisions.md`, "J8a-3".
  - **J1b done (2026-10-31)**: `srvSnapOwn` (`SnapRO.lean`) in `applyStart`/`applyRes` and
    through `applyAll.spec`/`specOn` (the user's decision (A): `applyAll_model`'s and
    `server_apply_all_on`'s statements changed); since 2026-11-01 also `srvKVCloser` and `pathOwn`,
    in `NewServer`'s built part (its three specs' text changed, the user's decision;
    `notes/decisions.md`, "D22 J1b"). No axiom, no `sorry`.
  - **The rest of D22 after S8d** (`notes/snapshot-sj-plan.md`, stages J*/L*): J0 (design) done;
    **J3 done (2026-10-26)**: the storage's three snapshot methods logically atomic over
    `memSnapTokG` (the application's key `ak` stays with `CreateSnapshot`'s caller, not in the
    shared part), the old triples corollaries (`MemstorageAU.lean`), `examples/raft/kv` on them; J4
    starts from `MemoryStorage.{Compact,CreateSnapshot}.wp_shared` (`notes/decisions.md`, "D22 J3").
    **J5 done (2026-10-26)**: the applied index's atomic at most its ghost (`srvAppliedBody`),
    `applied_jump` (the ghost jumps, the atomic stays: Go's lag), the write counter decoupled
    (`srvWTTaken`, a count the apply functions raise by the entries applied; `applyRes` keeps
    `ai ≤ w`, J8a's to make conditional). No axiom (`notes/decisions.md`, "D22 J5").
    **J4 (part a) done (2026-10-26)**: the storage's token shared (`srvSnapState`: its ghost part in
    `srvStorTokN`'s invariant, allocated by `run` after `Snapshot()`), `compactRaftLog` over it
    (`Compact.wp_shared`), `storage.Release` over any `Rm`. **`EtcdServer.snapshot` still an
    axiom**: `CreateSnapshot` needs the created snapshot's registry certificate, and the server has
    no registry authority (`bootOk`), nor yet J1a's bundle at the apply thread; J4b's brief, and an
    L3 obligation (`ep.confState`'s certificate), in `notes/decisions.md`, "D22 J4". The ceiling
    `γsc` moved to J6b.
    **J4b done, on `lean` (2026-10-27)**: `snapshot` (and `verifyConsistentIndexIsLatest`) translated and
    proved over `snapshot.specFull` (`SnapTakeProof.lean`), not linked: the axiom `snapshot.spec`
    stays until `specFull`'s premises (the registry `memCertReg` from `bootOk`, J1a's disk bundle,
    `ai ≤ ci`, `KV().Commit()`'s resources) reach `applyAll` (`notes/decisions.md`, "D22 J4b").
  - **J7 of the S-j plan done (2026-10-26)** (`notes/snapshot-sj-plan.md`; `notes/decisions.md`,
    "D22 J7"): `SnapRecvFacts.lean` (no `sorry`) derives `specSnap`'s `hpre`, `hkI`, `hlease`,
    `halarm`, `hauthb`, `hmemb`, `himg`, `hA'` (`snapRecv_image`, the `SnapImageFacts` record),
    the restored log `R` and `certOk` with the KV jump (`snapRecv_kv_jump`, `kvApplied_of_jump`),
    from `srvImage`, the apply thread's state and the KV invariants; +1 axiom
    `membership.clusterImageOk_restModel.wp_proof` (not pure: it ties the cluster by `clusterMem`).
    **J7b done (2026-10-26)** (`notes/decisions.md`, "D22 J7b"): the two premises J7 left.
    `imageAt` carries `IdxWf (kvModel γk A) []` (the sender's sole writer's, `soleWriter_idxWf`;
    `imageAt_of_snap` takes it as `hwf`), and `SnapImageFacts` gains `hRok` (`restoreLogOk R`,
    with the model's non-empty, lease-free revisions of a plain log, `KVModelRestore.lean`) and
    `hlen` (`snapRecv_kv_jump`'s bound). `hmeta`: `specSnap` takes the image's stored term `tI`
    (generalized, not the snapshot's `Metadata.Term`: the consistent index's protocol tracks no
    term, restore reads none), which `hmetaI` gives. No axiom, no `sorry`.
  - **S-j, the receiver** (`raftNode.start`'s snapshot branch; `applySnapshot` past the empty
    case: the backend swap, the `Recover`s, `kv.Restore`, the transport's peers re-made; +6 to +8
    axioms estimated): waits on the epochs. **S-k** (the quota after the swap, stage L1) **done
    (2026-10-26)**: already covered by the statements (the axiom over any backend, `isQuota`'s
    triples without precondition, no quota predicate holding a `bOpen` share or naming a backend;
    a closed backend's `Size()` is its last value); docstrings only (`notes/decisions.md`, "D22 L1").
    `s.alarmStore` stays read-only, `Recover` to be translated and proved ("D22 fork fixes"
    below).
  - **S-l, lifting the bound** (last): `bootOk` without `"%Hnosnap"`, `NewServer.spec` without
    `receiptBound ≤ SnapshotCatchUpEntries + 1`, putget/putget3 at etcd's defaults, their closed
    theorems re-checked. The stages: `notes/decisions.md`, "T-S: the snapshot path, scope and
    staging (D22)".
  - **D22c revisited**: done (2026-10-23), section "D22 the backend over every bucket" below;
    the compaction keys (`bkNoCmp`) stay an opaque token.
- **Kubernetes' etcd3 storage backend (D30).** The unary methods and the driver's closed theorem
  `k8s_etcd3_safe` (no list traffic, no faults), no `sorry` of its own since 2026-11-05 (`revRoom`,
  D30n, gone by H-rr1: `notes/decisions.md`, "The KV updates hand back the revision room";
  `client_ctx_field` and `kvIs_ne_null` proved that day); next: `GetList` (phase 5, blocked on G2 and `Range`'s error identity), the watcher (G1).
  `notes/k8s-etcd3-plan.md`; decisions D30a-n, D37b.
- **Raft.** The static `ownRaftPhys` is a sealed alias of `ownRaftPhysC` since 2026-10-24
  (`ownTracker`, `ApplyCCOk`, `SwitchOk` gone; "Clean-up: unused declarations, the static
  `ownRaftPhys` an alias" below); the predicate itself goes with the static mode.
  `ownRaftGhost`'s `md : Bool` (tried and reverted). Raft's 42 linked results that no
  closed theorem reaches (the storage's snapshot path, the public `RawNode` methods,
  `ProposeConfChange`/`TransferLeadership`/`ForgetLeader`, ...); etcd's server is parametric in
  raft's mode since 2026-10-25 (T-M M3, D43 "M3 carried out"; its examples run the static mode, a
  dynamic one needs the membership writers and a stopping server, M4-M8). All in "Clean-up: unused
  declarations removed, ..." below.
- **The witness part.** The premises W4 left (`notes/raft-witness.md`, "W4"): configuration
  changes and snapshots only at witness-free configurations (status-history.md, "Witness
  support, W3b-A").
- **Client and examples, duplication.** `notes/dedup-plan.md` (2026-10-22): 9 exact duplicate
  lemmas, the points-to-halves, set-replicate, option-fold, namespace-mask and option-model
  families, the watch facts proved twice over two models, the thread-token wait groups of the cache
  and leasing (Perennial's `tokJoin` plus owed tokens), the witness part's 26 identical files;
  ordered steps, the Perennial lemmas first. Applied (branch `dedup`): A, B, C5 (i), C7; C8
  checked and left; C1-C4, D landed in Perennial (`f97c83add`, the pin) and the local copies
  deleted; C5 (ii)-(iii) judged not worth it; C6 and E wait on their decisions.
- **Client.** `concurrency`, `recipes` and `leasing` are verified but in no closed theorem. (The
  retry-bound tracking went on 2026-10-22, branch `retry-bound`: "Clean-up: the watch client's
  joins, ..." below.)
- **Leases in the KV model (unit T3).** The lease table in `KVState`, leased puts and
  transactions; discharges `kvLeasedPutTodo`/`kvLeasedCommitTodo`
  (`client/v3/ServerKVPut.lean`), which the recipes' results take; needs `lessor.Revoke` proved
  (status-history.md, "Open work: the client→server path ...", item 1; `notes/decisions.md`,
  "Unit T3").
- **cachekv.** A check of the cache's `Get` after the writers: the check and its law proved
  (2026-11-02, `checkGet`, `GetCheck.lean`), not wired: the cache's `Get` spec answers etcd's state at
  a snapshot revision at or below the requested one, not at it; strengthened in three stages
  (2026-11-02: `etcdStep_restrict`, the store's gap certificate, the demux's quiet certificate):
  `cache_Get` now answers etcd's state at the revision asked for, and `Main` checks it (2026-11-02:
  a `Get` of the prefix at the highest `Put` revision, `checkGet`; `GetFailed` for its error,
  `etcd_cache_safe`'s results `{0, 1, 2, 3}`; `notes/decisions.md`, "cachekv checks the cache's `Get`");
  and (2026-11-03) progress notifications: `cache_Watch_delivery` states them quiet
  (`watchProgressQuiet`), `Main` checks one is not past the events (`checkProgress`).
- **Initialization.** `os`'s and `strconv`'s four init axioms (`os.opaqueInitsOk`,
  `os.initFuncsOk`, `os.Stderr_init`, `strconv.opaqueInitsOk`) need a Perennial change
  ("Trusted initializers" below; deferred, the user's choice).
- **Out of scope for now** (the user's choices, 2026-10-14/15; status-history.md, "Open work: the
  client→server path ..."): crashes and durability (persist-before-send is neither stated nor
  checked; Perennial's Lean port has since gained crash semantics, `goose_crash_adequacy` and
  `goose_dist_crash_adequacy`, with no crash WP; the findings of a planning pass, 2026-10-28,
  are in `notes/raft-durability-plan.md`, whose design the proof will not follow); floats (`Promote`,
  `scheduleCheckpointIfNeeded` stay axioms). (The client libraries on top of the server, out of
  scope then, have since been verified: cache, concurrency, leasing, recipes.)
- From the old "Next" list (status-history.md, "Next"): follow the Rocq RawNode branch past
  `857d09190` (its worktree has an uncommitted edit to `proof_RawNode__Ready.v`, not ported).

### Open Perennial changes (`notes/perennial-changes.md`, "Open")

- `word`'s caches shared between parallel declarations (workaround here: one proof's heartbeat
  limit raised; "`word`'s shared cache" below).
- `wp_if_destruct` on a loop condition left as `#(decide P) = #true` (workaround: converted by
  hand in `v3rpc/checkIntervals.lean`).
- Goose: field selection through a type alias of a struct: the k8s watcher and compactor (fixed on
  Perennial branch `goose-unalias`, 2026-11-04, waiting for the push and the pin bump).
- Goose: imports of packages whose types a body names, and same-named packages (a silent
  mistranslation).
- Specs of `reflect`: the k8s store's unary methods.
- Goose (client-go survey, 2026-10-26): a generic struct's promoted methods through a pointer (C2:
  blocks the workqueue's interface calls), an axiomatized alias's name (C3), `min`/`max` of a named
  type (C4: `flowcontrol.Backoff.Next`), a field named like a type (C5: `intstr`), range over a
  string (C1: `resourceversion.isWellFormed`).
- Standard library: `encoding/json`, `encoding/base64`, `path` not translated (`iter` is now
  Perennial's); specs of
  `strconv`, `fmt.Sprint*`, ...; `hash` (types-only here; `hash/crc32` has no model).

Landed: the three proof idioms (a synchronous SPSC channel, a thread-token join,
`wp_fork_tok_upd`), in the pin `537c426e0` ("Perennial idioms" below); `WithTimeout`/
`WithDeadline` of `Background()`, in the pin `c25bef57e` (2026-10-23, the client-timeouts plan's
T3). Range over a function (`iter.Seq`/`iter.Seq2`): in the pin `edcadb1e5` (2026-10-27); the k8s
store's `GetList` is still names-only.

### Plan files (`notes/*-plan.md`)

- `restart-plan.md`: stopping a member and starting it again on its data directory
  (`examples/etcd/restart`). Scope decided (Q1-Q6 as recommended, 2026-11-02); R1 done (the Go
  program, its test, the translation); **R2a done** (the example's layer drafted); next `Run`'s
  glue and R2c.

- `k8s-daemonset-plan.md`: the Kubernetes DaemonSet controller (`pkg/controller/daemon`): prove
  `MaxOnePodPerNode` (kubernetes/kubernetes#139657's robustness test) of the real controller over a
  model API server, client-go's informers and leaf libraries verified (D49). **Active**: phase 0
  done (the model, the pin `878cfa6c4cc7`, `dsmain.Main`), phase 1 done but the informers' half
  (`notes/k8s-clientgo-goose.md`, `notes/k8s-daemonset-goose.md`: gaps C1-C8, D1, D2), phase 2 in
  progress (workqueue, consistency store, thread-safe store proved), phase 3 mostly proved; C2, C8
  and D1 closed by the pin `ad74ee4f6` (2026-10-28), D2's fix in it too (the exclusions not yet
  dropped). Next: D2's body hypotheses discharged, then phases 4 (informers) and 5 (controller).

- `m2-storage-plan.md`: M2's storage side (the backend-cmp Probe's P3, S1-S3): compaction mode in
  the watchable store's construction, the boot's budgets, `writerOwn`'s count. **Draft** written
  (branch `m2-storage`); Q1 (R2-7's timing) answered (a), the supply per compaction, and drafted;
  Q2 (the drafted statements) open; step 2 (restore in compaction mode) drafted, Q4-Q6 answered;
  review round 3 repaired (the Q2 list at 26 items); Q7 answered (a); review round 4 repaired (A1/A2
  by evidence; the Q2 list at 37 items, approvable now or waiting; Q8 open: the index writer's
  receipts over a compacted image).

- `compactor-pilot-plan.md`: the spec-first pilot (step 3 of `spec-first-plan.md`) on etcd's
  auto-compactor (`v3compactor`). **Done** (2026-10-27: the 14 functions specified, reviewed,
  tested, frozen and proved, no spec revision after the freeze; the server side as M2, S1-S4,
  `EtcdServer.Compact` proved, `etcd_compacted_safe`/`etcd_compactwatch_safe` with the compactor on in revision
  mode). C3's store law and server stage done (2026-11-02; the server stage: the cluster's retention
  `cret` and permit `kvCmpPermit`, which every compaction carries). The store law (in place of M2's S5: the store's compaction permit
  `crevPermIs`, fixed at creation, kept of the compaction revision by both locks' resources,
  `store.Compact`'s premise, learnt by transactions and the watch's compaction response;
  `notes/decisions.md`). Periodic mode done (2026-11-02: `NewServer` with the periodic compactor
  at `cret = 0`, `putgetc` in periodic mode at 10ms). The read-side law and C3's watch side done (2026-11-02: a watch's compaction
  response's revision is the cluster's permit, `cmpOkOf` in `watcher.Watch.spec`'s elements;
  `compactkv` checks in Go that it plus the retention is at most a later `Get`'s revision;
  `notes/decisions.md`, "C3's watch side"). C3 is done.

- `spec-first-plan.md`: discover and test the specs (internal and trust-boundary) before the bulk of
  the proofs: scope and top-level statement first, a top-down spec skeleton with glue proofs, trace
  testing of specs against the Go code, a few sampled proofs, then freeze. **Proposed**; steps 1-2 done
  (64 sampled spec revisions: 23 caller needs, 20 scope, 3 false behavior, two of them trust-boundary
  axioms; data in `notes/spec-first-study/`). Step 2: 31 of the 44 axioms known false have a refuting
  Go execution; the prototype `etc/spec-test/bbolt` (spec-guided call sequences) refutes all three
  false bbolt rows, among them the `wBkt` trio (since fixed, generations) (`nonissues/bbolt-deleted-bucket-handle.md`), with
  no false alarm in 10 000 runs of the corrected specs; the widened `Bucket.Delete_kv` (backend-cmp F3, a key the same
  write transaction's cursor returned) survives 30 000 runs (2026-10-30).

- `kep-6404-plan.md`: KEP-6404 (GETs served from the watch cache): prove a cached GET is a
  linearizable read and the conflict re-read is fresh enough. **Active** (branch `kep-6404`): the
  watch cache translated, its store's writes and lock-free read proved over the B-tree (a quarter
  ghost split; the indexer's `updateElem` over its nested maps too), the freshness wait and the cached GET
  (`WaitUntilFreshAndGet`: the key's value in a published state at the requested version or
  later) proved and linked (`cacher/Link.lean`, resting on four trust-boundary axioms and no
  `sorry`), with `btreeStore.Replace`, `Cacher.get` (unlinked: `Cacher`'s type is axiomatized),
  `apierrors.NewTimeoutError` and the etcd3 store's `GetCurrentResourceVersion`; tying the
  published states to etcd's next (blocked on Goose's G3 for `processEvent`); a bug found
  (`nonissues/k8s-watchcache-index-error-partial-update.md`).

- `auth-plan.md`: etcd's authentication and authorization (the auth store, RBAC at the API
  layer, an auth-enabled closed theorem; etcd-io/etcd#22595, #22540). **Active**: A0 done
  (2026-10-23, the authorization model `auth/Model.lean`, the contracts over it,
  `notes/auth-matrix.md`); A1 done for the checks and the API layer (2026-10-23,
  `apply/AuthClass.lean`; the method-level statement is its follow-up); S1 done (2026-10-23,
  `authpb` as data, schema's auth backend's read side over the buckets, the store's contract
  with the mode; "The auth backend's read side (S1)" below); S3 done (2026-10-24, the store's
  checks return the model's verdicts in every mode, `isAuthStore_of_authInv` in the store's own
  mode, the verdict's shape corrected; "The checks compute the verdicts (S3)" below); S2 done (2026-10-23, the
  permission cache computes the model's coverage of a recorded state, the bytes-affine tree's
  three facts axioms until S2b; "The permission cache (S2)" below); S4b done (2026-10-24, the pin at Perennial's sort specs, `hasRootRole` proved, the revocations and `RoleDelete` as model steps; the grants left; "S4b of the auth plan" in `notes/decisions.md`); S2b done (2026-10-24, the
  tree's proof generic in the key representation `adt.KeyRep`, the three axioms theorems,
  `Contains` proved; "S2b of the auth plan" in `notes/decisions.md`); A4 done (2026-10-24, the
  registered watcher's authorization in the stream specification; "The watch shapes (A4)"
  below); A3's API layer done for the Auth service (2026-10-24, seventeen gRPC wrappers over the server's methods as contracts, fourteen entry points over `raftRequest` as a contract, three unproved (`Authenticate` for a package fact, `UserAdd`/`UserChangePassword` names only); "The Auth service at the API layer (A3)" below); S4 begun (2026-10-24, the
  admin operations as steps of the model's state: `AuthEnable`, `AuthDisable`, `UserAdd`,
  `UserDelete`, `UserChangePassword`, `RoleAdd`, `Recover` proved over the write side's contract,
  +2 axioms; "S4 of the auth plan" in `notes/decisions.md`); S4's apply part (2026-10-24, the six
  proved operations as model steps at the apply layer, `apply/AuthSteps.lean`; "S4's apply part" in
  `notes/decisions.md`); S5b in part (2026-10-24, the simple provider's `info` and `assign` over a lock invariant, `assign`'s `Authenticate` context premise; "S5b of the auth plan, in part" in `notes/decisions.md`); S5 begun (2026-10-24, the token
  binding over the provider's contract, `AuthInfoFromCtx` and `Authenticate` carrying it, +2
  logging axioms; "S5 of the auth plan, in part" in `notes/decisions.md`); S4c (2026-10-24, the
  decoded messages the caller's, `UserGrantRole` and `HasRole` proved; "S4c of the auth plan" in
  `notes/decisions.md`); S4d (2026-10-24, `RoleGrantPermission` proved at the store and the apply layer: every admin operation a step; "S4d of the auth plan" in `notes/decisions.md`); A3c (2026-10-24, Lock and Election over the server's client as a contract, six of seven handlers; "A3c of the auth plan: Lock and Election" in `notes/decisions.md`); the reads, S5's rest
  (the simple and JWT providers; S5c, 2026-10-25: `isValidSimpleToken` proved on a context, "S5c of the
  auth plan, in part" in `notes/decisions.md`; S5d, 2026-10-25: the admin share, the simple provider meeting the contract over `RunSpec`, "S5d of the auth plan"), `Observe` and `v3client.New`, E open.
- `membership-plan.md`: membership changes in the server (track T-M, D21d (B)): the server in raft's
  dynamic mode, a member removed at run time (then added), the stopping server. **Planned**
  (2026-10-25); M0 in part: Q1-Q4 decided (D43: removal only, pre-vote and `StepDownOnRemoval =
  false` proved in the dynamic mode, the removed member's own stop). **M2 done** (2026-10-25, branch
  `membership-m2`): raft's dynamic mode with pre-vote on (M2b), `StepDownOnRemoval` off (M2c) and a
  new cluster's boot log (M2a: `StartNode`/`Bootstrap` in either mode); D43, "M2a"-"M2c".
- `client-cut-plan.md`: cuts between clients and members in linkv3p. **Finished** (2026-10-21,
  K0-K4; K2 dropped, D26).
- `client-timeouts-plan.md`: the examples' clients configured as etcd's clients are in practice
  (etcdctl's dial, request and keepalive timeouts; every call under `context.WithTimeout`).
  **Finished** (2026-10-23: T0-T2 on `client-timeouts`, T3 on `with-timeout-bg`; "The examples'
  clients configured as in practice: request timeouts" below).
- `dedup-plan.md`: duplicated and near-duplicated lemmas in the examples, the client and the
  cache (an audit of 2026-10-22: exact duplicates, lemma families, Perennial candidates, the
  witness part's copies). **Active**: A, B, C1-C5 (i), C7, D done (the Perennial lemmas landed,
  the pin `f97c83add`); C6, E wait on decisions.
- `k8s-etcd3-plan.md`: the Kubernetes etcd3 storage backend. **Active**, planned (D30).
- `leases-plan.md`: leases in the KV model (unit T3; `kvLeasedPutTodo`/`kvLeasedCommitTodo`
  as theorems). **Active** (2026-10-24): L1 the model's lease table (done), L2 `lessor.Revoke`
  (done), L3 the apply thread (L3a, the model's table, done; L3b leased writes, L3c grant and
  revoke, L3d), L4 the server's entry points, L5 expiry (open question Q1), L6 the client.
- `restore-plan.md`: proving `store.restore` and closing `store.Restore` (R0-R6). **Finished**
  (2026-10-24). `restore` is proved, with data, and `store.Restore` is proved over its ghost moves;
  both axioms are gone. In R6's fingerprint check, no closed theorem's text changed. The
  server-based examples' `*_safe` theorems reach the R5a clean-view flag through `bootstrap`'s
  contract (`newPost`), which is true of `bootstrap` at the pin (the plan, R6).
- `keepalive-plan.md`: keepalive and failover on a silent partition. **Finished** (2026-10-21,
  D28).
- `linkv-txn-plan.md`: linkv over Delete and Txn. **Finished** (2026-10-20, `etcd_txnlin_safe`).
- `linkv3p-txn-plan.md`: linkv3p over linkvtxn's workload. **Finished** (2026-10-20).
- `partition-plan.md`: linkv3p under network partitions. **Finished** (2026-10-20, S0-S3b).
- `raft-retarget-plan.md`: raft v3.7 over protobuf-go v2. **Finished** (R0-R8b, 2026-10-15/16;
  status-history.md, "Retargeting raft to v3.7, stage R0" to "stage R8b").
- `read-retry-plan.md`: read retries with the default configuration. **Finished** (2026-10-21,
  D29).
- `watch-cut-plan.md`: watches across a cut. **Finished** (W4, `etcd_partition_watch_safe`, 2026-10-22:
  "Watches across a cut" below; the plan's own Status line predates W1-W4).

Other notes in use: `notes/snapshot-receiver-epochs.md` (S5's plan),
`notes/snapshot-rest-buckets.md` (D22c revisited), `notes/raft-witness.md` and its companions,
`notes/perennial-changes.md`, `notes/audit.md` (the axiom audit).

# Raft and the witness part

In status-history.md: "Durability stage II (p)", "Durability stage II (s)" (2026-11-02), the raft v3.7 retarget ("Retargeting raft to v3.7, stage R0" to "stage R8b"), reconfiguration (stages 0, A1-A3, B1-B8, D, L, N), the read index and proposals (stage R, stage F), CheckQuorum and PreVote, the multi-member stages "D21 M0" to "D21 M6", and the witness stages W1-W3b-A and W5.

## mvcc's API redesign, for etcd and the randomized tester (2026-11-03, branch `mvcc-api`)

**2026-11-08, the merge with `lean` and the clients** (`notes/mvcc-client-merge-plan.md`; per-track hand-offs `notes/mvcc-merge/`): `lean` merged twice; reader tokens (the user, `notes/decisions.md`'s last two mvcc entries), `mvccImage_stop.law`, `mvccStorageFor_rest.law`; every client of mvcc reproved over the API; the full build green, trust base unchanged; for the user's review before landing: the plan's last section.

**The migration (2026-11-05, strict M1, the user).** Parallel tracks in this worktree, each owning its
packages' files (`notes/mvcc-migration/<track>.md`, the hand-offs): mvcc's internals and the API's
proofs (`notes/mvcc-api-invariants.md`'s hand-offs), txn, the server and lease, v3rpc's watch, the
tester. Builds beyond the mvcc library are red until the migration ends; the order is by risk
(`notes/mvcc-api-risk.md`). Proved over the API so far: the watch chain (every `WatchStream`
contract, `NewWatchStream`, `wsRecv_ok`, `wsChan_recv`, `wsSentLb_zero`), `mvccImage_fresh`,
`mvccBackend_agree`, `mvccW_alloc`, `reach_logWf`; the snapshot law over `snapObs_M1`; txn's package
(no `sorry`); the server's KV invariant and builders. API changes since the freeze, each from a
proof: `wsChanNames`, `Compact`'s `1 ≤ rev` (the user), the snapshot law for compacting stores (the
user, the backend axiom strengthened twice), `mvccW_alloc` with `mvccW`, the `Range`/`DeleteRange`
posts' log facts and `Changes`' sign (txn's).

The user's plan: specs for mvcc strong enough for etcd's proofs and the randomized tester
(`examples/mvccrand`, `notes/mvccrand.md`), as simple as possible, frozen; then informal invariants,
frozen; then the proof. **Status: the spec frozen, then reopened before the proof** for what the
clients need (rounds 14-16: the sort facts at the `Range` contracts, the image with its receipt
`mvccImage`, the receipt at each step that changes the history, the sender's image for a store that
never compacted; the relative revision budget dropped), **and frozen again with the client packages'
specs** (`notes/mvcc-api-clients/`; `notes/decisions.md`, "frozen again"). The backend `Snapshot`
axiom strengthened (the user, 2026-11-04, round 16's F1): its observation sees the compaction keys'
committed values (`fkdOwn`), so `mvccImage_snapshot.law` covers a compacted store. **Stage 1 under strict M1** (2026-11-04, the user: no scaffold, the riskiest part first,
`notes/decisions.md`): the scaffold removed, the watchable store's slot, the writer's slot carried
from `Write` to `End`, `Api/SentInv.lean`; **10 `M1-REPLACE` placeholders** (`M1Placeholders.lean`'s
five lemmas at 10 sites, five local in `RestoreMoves`), each replaced when its proof is rewritten
against the API's contract at stage 2; the mvcc library builds, beyond it the build is red
(`notes/mvcc-api-invariants.md`, "Hand-off: strict M1"). **Stage 2, the watch chain** (2026-11-05,
"Hand-off: stage 2, the watch chain"): the stream's history and the watch predicates sealed over it,
`wsRecv_ok.law` proved (no frozen statement found false), the history's steps (`Api/StreamSteps`),
and the history wired into the channel invariant (`chanApi`, after `WatchModel` split the log model
out of `InvWatchStore`); one more placeholder, `chanApi_send_M1` (a send's `stepOk`, at the two send
sites); the senders' tokens (`regTok`, `cancelTok`, `chan_recvEvs`); `wsChan_recv.law` proved (the API
view tied to the channel's received prefix); **exactness per watcher** (2026-11-05, "Hand-off: stage
2, exactness per watcher"): §4.4 found true of the code, `rangeEvents` without its no-duplicate
premise, the internal delivery exact or `doomed`, `syncWatchers` per member, the registration without
`watchNoDup`, one saved filter set per watcher; **the sends' facts** (2026-11-05, "Hand-off: stage 2,
the sends' bounds"): event positivity (`WatchPos.lean`, `evsWf_pos`), every watched log a lower bound
of the API's notified log (`evLog_nlLb`), every response's revision one of it (`revApi`), a
compaction response's at most the API's compaction revision (`cmpPerm`), and the delivery
certificates that gather a send's facts at one pair of bounds (`WatchSendApi.lean`); then the registration
at the exact sent count with `Watch`'s update, the cancel tokens, **the stream's seven contracts and
`NewWatchStream`** proved, each send's `stepOk` with them (`chanApi_send_M1` deleted; 2026-11-05,
"Hand-off: stage 2, the sends' stepOk, Rev and NewWatchStream"): the watch chain is done; `isMvcc`
defined as far as `NewWatchStream` needs; next the store's and transactions' contracts.
Before it, stage 1 begun:
the importable list `etc/api/mvcc.txt` (the API, its vocabulary still in 12 internal modules, 90
modules of debt today's clients import), its interfaces and layout baseline; the vocabulary's
lemmas (`notify_notifiedLog`, the `logCh` rewrites, `pendItems_nil`) and `reach_logWf` proved; the
watch stream's saved filters (`ApiGhost.lean`: ghost values must be countable, so a watcher's
filters are saved as a discrete code, agreeing with no later); `Api/Ghost.lean`, the store's API
ghost state (view, pending revision, compaction lower bound, share token, the writer's frozen flag)
with its allocation, agreement and update lemmas; **the slots in place** (2026-11-04,
`notes/decisions.md`, "the slots in place", superseding the parallel copies `Api/InvStoreX.lean`/
`InvWatchX.lean`, retired): today's `revMuBody`, `writerL`, `writerInvBody` carry slots keyed on
`StoreNames.api`, trivial at `none` (`isStore`'s `%Hapi`), the writer's frozen state among them;
every store proof that opens the locks carries them, today's statements unchanged;
`Api/Instance.lean`: the API's side, freeze and thaw. Next (`notes/mvcc-api-invariants.md`,
"Hand-off: the slots in place"): the watchable store's and the stream's slots, `isStoreA`, the
generic slot-changing steps, then `ApiImpl.lean` (2026-11-03,
`Spec/go_etcd_io/etcd/server/v3/storage/mvcc/Api.lean`, `ApiState.lean`, namespace `mvcc.api`, beside
today's specs; the design and every decision in `notes/mvcc-api-candidate.md`, "Rounds 10-11" on,
"The freeze"); **the invariants frozen** (`notes/mvcc-api-invariants.md`, round 3, after two
reviews; §4.3 superseded by round 15); next the proof: stage 1 sequential (namespaces under
`mvccN`, done; the new ghost state; the predicates' definitions), then the contracts and laws in
parallel.
In short: 8 opaque predicates; canonical specs per (concrete type, method), each its interface
method's contract at the type, with interface bundles as `sync.isLocker`; every method verified
before kept; one pure watch guarantee, with compaction (one condition); the backend's resources from
any opener; shutdown out of scope (etcd's is buggy). This branch was cut from `lean` for the
invariants and the proof (decision 4): the tester is re-translated at `lean`'s pins (Goose project
`mvccrand`). Round 9's candidate proof (an abstract mode over the old internals,
`notes/mvcc-api-proof-plan.md`) stays on `worktree-mvcc-rand-tester`, not carried over. The seven findings
found on the way are ported (2026-11-03): four in `issues/` (a read on a removed member crashes
it, `etcd-read-after-backend-close-panic`; `HashByRev` after a restore, and after `Compact(0)`; the
hash's race on the current revision, fixed upstream by #22609), three in `nonissues/` (the progress
request's lock order, a precondition etcd's server meets; a watch from the compaction revision, a
revision changing a key twice, which etcd never makes through mvcc; a negative watch start
revision, which gRPC rejects); none blocks the proof.
**2026-11-06, the API over mvcc's storage abstraction** (the user, `notes/decisions.md`, "mvcc's API over its storage abstraction, not etcd's backend"): proving `New`/`NewStore` showed the open law tied to etcd's concrete backend (`newPostKP` at any `P`, true only under `bridgeParams`); the API now names no `backend.` term (`MvccStorage`, `mvccStorageFor`, `storageHook`/`storageReq`/`storageRest`, `mvccReaderN`), and etcd's backend is one implementation, in the bridge module `mvcc/EtcdBackend.lean` (`etcdStorage d`, `etcdStorage_open.law` proved, `mvccImage` and its laws). Phase B (the store's internals over the contract, so other implementations can build `mvccStorageFor`) follows M3. The tester: every function with a spec proved but `writer.revoke` (one `sorry`); `watchCheck.receive`/`complete`/`register`, `writer.run`, `runChecks` left. The server: the apply chain to `KVOutcomeOn` built before the restatement; both clients are migrating to it.
**Stage 2** (2026-11-05): the watch chain and the stream's contracts done; M2's
`mvccImage_snapshot.law` proved over one placeholder, `snapObs_M1` (the store-side tracking of the
compaction against the backend, left); `mvccImage`, `mvccBackend` defined; the hand-offs at the end of
`notes/mvcc-api-invariants.md`, the newest last.

**2026-11-06, after the coordinator was stopped** (one session, `notes/mvcc-api-invariants.md`'s last two
hand-offs): the stopped tracks' in-flight work finished; the watchable store has no sole writer (the lock owns the
notified log, the store the writer's tokens and pin: `notes/decisions.md`); `KV.Write`/`Put`/`DeleteRange` at both
types and `KV.Rev`/`FirstRev`/`Range` at `*store` without hypothesis; `mvccDeleter` proved (`rdCalls`). Placeholders
left: `slotF_excl_M1`, `wsSlot_step_M1`, `RestoreMoves`' three (all `KV.Restore.contract`'s), `snapObs_M1`.
## bbolt's top-level test (2026-11-03, branch `bbolttest`)

`examples/bbolt/bank` (its `README.md`) is the target of bbolt's adequacy theorem: `Boot(dir)`, one
boot of a node running a bank over real bbolt, whose panics never fire, however often the node
crashes, if bbolt's transactions are durable and strictly serializable. Recovery checks that the
balances add up (atomicity) and that every transfer acknowledged before the crash is in the
database (durability, against a witness file whose slots are guarded by flag bytes, crash-safe under
the Linux file extension's crash relation); three clients then run transfers and snapshot reads
through the lintest driver, whose trace porcupine checks from the recovered state (strict
serializability). An environmental failure stops the clients and `Boot` returns.

- **Translation.** bbolt is the fork `upamanyus/bbolt`, branch `goose-lean` (`3207bac`), with its
  bodies, translated by `etc/goose.py`'s project `bbolt` into the parallel tree `Bbolt/` (lean_lib
  `Bbolt`); the main tree keeps the etcd project's names-only `go.etcd.io/bbolt`. The test is project
  `bbolttest`, a Go module of its own (`examples/bbolt/bank/go.mod`, checked against project `bbolt`'s
  pin by `GO_MOD_PINS`). Their `os`, `syscall`, `golang.org/x/sys/unix` and `io/fs` are project
  bboltfs's, `hash/fnv` and `encoding/hex` the main tree's (names only).
- **The Perennial pin** moved to `c3c7ea790` for it: goose crashed on `x++` of a 16-bit integer
  (`Bucket.Stats`).
- **Not done:** specs and proofs. The functions bbolt reaches with no body yet: `hash/fnv.New64a`
  (`Meta.Sum64`), `os.Getenv` and `strings.ToLower` (`common.Verify`; its closures call
  `reflect.DeepEqual` when `BBOLT_VERIFY` is set), `os.Getpagesize`, `log.New`. The old bbolt proofs
  (`old/bbolt/`) predate Perennial's byte memory.
## The whole-`bootOk` review (2026-11-03, branch `bootok-review`; frozen)

`bootstrap`'s two trusted contracts (`bootstrapContract`/`bootOk`, `bootstrapRestartContract`/
`bootOkR`) reviewed as a whole (three reviewer rounds, a Go test `etc/spec-test/bootstrap/`) and
restated per the approved candidate 3 (`notes/decisions.md`, "The whole-`bootOk` review"): A
(`bootWB`, `bootLeft`, `bootBackend_of_bootLeft` in `BootBackend.lean`), B3 (`lateWBR`), C
(`bootCfgOk`, `bootCfgFresh`, the restart's premises), G, the cleanups. No axiom or `sorry` added;
the TCB baseline and every collection unchanged; no interface changed. The spec test
(`etc/spec-test/bootstrap/run.sh`, `TMPDIR` under `.lake/`: `/tmp` is too full for the WAL's
preallocation) passes with only H in `knownFalse`.

Open:
- **D: the one-shot `Hclose`: done (2026-11-04, R-D1, branch `oneshot-close`, and R-D2, branch
  `rd2-auth-currency`; `notes/decisions.md`, "R-D1: the one-shot Close" and "R-D2: the auth store's
  currency in an invariant").** The three `Close` methods are translated and proved
  (`bootstrappedServer.Close.spec` takes the backend's whole open token); `#Hclose` is gone from
  `bootOk` and `bootOkR`. `NewServer`'s proofs reassemble the token on both error paths:
  `watchableStore.Close` returns the loops' readers, `store.Close` the compaction job's resource,
  and the idle readers retire at once. The abandoned auth store gives its share back through
  `authAbandonM` (a new conjunct of `authStoreKit`'s post), proved in both modes: with auth on (R-D2)
  the store's currency is in a proved invariant (`auth.curInv`) keyed by readers' tickets inside
  `beRd`, and a holder of every ticket abandons the store (`auth.authRd_abandon`); the `sorry` in
  `authSrvTP_on` is gone. The leak on the error paths (the WAL and three goroutines) is
  `nonissues/etcd-newserver-error-path-leaks.md`.
- **E: no resource records a fresh data directory** (the persistent first-start contract holds for a
  directory already written; `restart3`'s members hold both contracts for one). To do in R2d with
  `srvFiles`' exclusivity: a durable-directory GooseLang extension giving each directory once.
- **H: the auth-on gap.** `srvImage` fixes the auth-off chain; a restart's `imageAt` cannot be met
  after `AuthEnable` (measured by the spec test). Open (Q7).
- **The final review's findings, repaired (2026-11-03, branch `boot-premises`;
  `notes/decisions.md`, "The boot premises"):** S1, the three-member examples' peers a parameter
  `ps`, a permutation of the names' ids (`BootFacts.perm`; putget3's and restart3's premises were
  false of Go, `etcd_putget3_adequate` vacuous); S2, `rnTickerOk` at `0 < d` and a theorem
  (`rnTickerOk_of_time`, gone from every example's premises, which it had made unprovable;
  since the follow-ups, branch `ticker-followups`, proved in `newRaftNode`'s proof over Perennial's
  `time` specs, `rnTickerOk` gone, "The ticker where it is made"),
  `Hraft`'s heartbeat the value Go computes, `NewServer` taking its sign (a zero heartbeat out of
  scope); M1, `dbOpensOk` widened and `walCreateOk` new, in both contracts' preconditions; M2,
  `Hdirps` out of `bootOk`'s post into `NewServer`'s premises. Both new premises are slots of the
  slot convention (`notes/spec-first-plan.md`): `raftNode.bootCfg cfg` (`RaftNodeApi.lean`, the
  heartbeat) and `rafthttp.bootCfg dir γ.vs` (`Net.lean`, the directory, a coupling the transport
  owns), sealed, used through laws (the examples' start chain carries `rafthttp.bootCfg dir ps`).

## The findings: issues and non-issues (2026-11-02, branch `worktree-issues-schema`)

`issues/` holds only bugs with a Go test that fails at current upstream `main` (etcd `1573d5941`,
or `a2e3642bc` for the findings added since; raft `c51f010c8`, bbolt `a4ef19710`; Kubernetes
v1.37.2, grpc-go v1.85.0, Go 1.27.3) and reaches the bug the way etcd, or a documented user of a
public package, uses the code: 68 of them, each written as the report we would file (title, what
happens, Expected, Impact, Reproduction with the pasted failing output, Cause; `issues/README.md`),
its test in `issues/<slug>/`. The other 87 findings (code reading, preconditions etcd meets,
documentation, tests only through internals, absurd configurations) are in `nonissues/`, each with
its reason. Every
file says whether it blocks the proof (`blocks-proof:`, 39 issues and 5 non-issues): `yes` when the bug
makes false the property a top-level adequacy test over the code checks, for a workload such a test
may use, whether the goosed fork carries the fix the proof needed or the proof sidesteps it with a
weaker spec or a premise on valid requests (the leasing KV; the user's definition, 2026-11-02); the three
findings that were on hold for etcd's private security process are not security reports under
etcd's `THREAT_MODEL.md` (`issues/README.md`, "Reporting privately"). The upstream drafts (`issues/upstream/`) are
folded into the files' `## Fix` sections, which the `upstream-report` skill's `check.py` renders
into the texts to file (`--print issue|pr`); `INDEX-reviewed.md` and `RANKING.md` are gone, and the
indexes are generated (`etc/issues-status.py --index`, `--check` in `etc/gates.sh`).
`issues/raft-conf-lag-model/` moved to `notes/raft-conf-lag-model/`. A bug only in the unmerged
etcd-io/etcd#22377 is in `notes/pr-verify/etcd-22377.md`. The examples' translated Go files keep the old paths in their comments
(`examples/{bboltfs,k8setcd3,kv,kvdurable,kvreconf,kvwitness,linkv3p}/*.go`, e.g.
`issues/nonissues/etcd-bridge-blackhole-twice-panic.md`), since goose copies comments into `Code/`:
change them with the next regeneration.

## Durability stage II (u): `RestartNode` at the `ConfState`'s point, the list bound derived (2026-11-02, branch `worktree-kvdurable`)

Report: `/home/ubuntu/spec-scratch/raft-durability/stageII-u-report.md`.

- **`RestartNode.spec`** (API, old → new): `(csm) (m)`, `confAt γ (max σ.b A) m`, `nodeConfig ⟨max σ.b A, m⟩`
  and the premise `Σ lengths of csm's lists ≤ 2^62` → `(csm) (a) (m)` with `max σ.b A ≤ a → a ≤ σ.commit →`,
  `confAt γ a m`, `nodeConfig ⟨a, m⟩`, no list premise. Raft hands the committed log out again from
  `max σ.b A`; the view at `(a, m)` already reflects the conf entries up to `a`, and
  `node.ApplyConfChange` takes only one at or past the view's index (`v.applied ≤ k`): the client's
  obligation to skip them is in the existing API. (II (r)'s narrowing assumed the client re-applies
  them; the view's index rules that out.)
- **The `RawNode` layer: `CapOk`** (`InvRawnode.lean`, a fourth conjunct of `LoanOk`): the
  configuration index at most the commit index; with a loan, at most the lent snapshot's index;
  with a snapshot pending and none lent, at most its index, as is `delivered`'s length. Kept by
  `LoanOk.keep` (new default `hca`), `LoanOk.step`/`step_xw`/`step_gxw` (new premise: the pending
  snapshot kept, or restored past the commit index with `delivered` below it), `acceptReady` (the
  lent snapshot was pending), `Advance` (both arms), `wp_applyConf_dyn` (new premises: `D` within
  the committed log handed out), `Bootstrap`, `RestartNode`. Read by `ownRawNode_capLoan`.
- **The node layer: `runCfg`** (`InvNodeChan.lean`): `rs.capplied ≤ (rsDlv rs).length` dropped; the
  driver's index `ca` now `ca ≤ capplied ∧ (ca < capplied → capplied ≤ (rsDlv rs).length)`.
  `runCfg_extend` transports `undecFree` only when there is a gap; `advance_complete`'s loan arm
  moves `cam` to the snapshot's index by `CapOk` (`ownRawNode_capLoan`), not by `capplied ≤ rsDlv`.
- **The list bound**: what raft needs is the progress map's size (`restore_prs_size`) and each list
  `≤ 2^62` (`assertConfStatesEquivalent`'s `Bounded`), both from the number of ids listed, given the
  lists' `Nodup` (`ConfStateOk`): `newRaft.spec`/`NewRawNode.spec` take
  `|listToSet Voters ∪ … ∪ listToSet LearnersNext| ≤ 2^62` in place of the lengths' sum
  (`restore_prs_size_ids`, `lists_bounded_of_ids`, `LemmasSnapCfg.lean`); `RestartNode` derives it
  from `confStateIs` and `CfgOk`'s `|ids| < 2^62`. `Membership.Valid` unchanged: the disjointness of
  `LearnersNext` and the incoming voters would bound the lengths only by `2|ids| < 2^63`, still not
  `2^62`.
- **kvdurable**: `Cluster.start` calls `RestartNode.spec` at its snapshot's index;
  `kd_RestartNode_at` and `kd_confAt_lists_le` deleted. `raft_kvdurable_porcupine_safe` rests on no `sorry`.
- kvreconf, kv, the server take `RestartNode.spec` as a hypothesis: no change.

## Durability stage II (t): the final merge (2026-11-02, branch `worktree-kvdurable`)

Report: `/home/ubuntu/spec-scratch/raft-durability/stageII-t-report.md`. (Stages II (p) and II (s):
`status-history.md`.)

- **Merged** `origin/worktree-agent-newraft` (`58c2a9fd3a`: II (o) `StartNode`, II (p) `RestartNode`,
  `wcommit`, `SdtTie` relaxed, II (r) `newRaft`'s window and the configuration point at the applied
  index). Conflicts: `RawNode.Advance`/`acceptReady` (their `SdtTie` beside this branch's `PhsOk`, at the
  new certification height `max dtk …`) and STATUS (its "Last updated" line had grown, by merges
  duplicating its entries, to 6.8 million characters, and a second such line of 0.9 million; the
  distinct entries before 2026-11-01 moved to `status-history.md`, "Last updated entries (2026-10-22
  to 2026-10-31)").
- **The restart path establishes this branch's conjuncts**: `RestartNode` gives `ownRawNode_intro` its
  `PhsOk` (the record the stored hard state, `hlb` zero, the commit below `offsetInProgress = last + 1`,
  no snapshot); `newRaft` gives `ownRaftPhysCV_intro` its `QOk` (both queues empty). No `durTie`
  commit conjunct exists here (II (q)), so II (p)'s warning needed nothing.
- **Raft rests on no `sorry` on the durability path**: `wp_RestartNode`, `wp_StartNode`, `node.wp_run`,
  `wp_Advance`, `node.wp_Stop` reach none (`etc/tcb-report.py --roots`); the eight `sorry`s of
  `newRaft`, `NewRawNode`, `newLogWithSize`, `setupNode`, `StartNode`'s and `RestartNode`'s triples are gone.
- **kvdurable adapted**: `StorageHolds`' new `S.wcommit ≤ σ.commit` holds of the image because each
  batch that writes entries or a snapshot writes its hard state with them (`img_ready_ok`,
  `img_ready_snap_ok`; a commit-only batch keeps `wcommit`); `readyFits` from the allocation
  (`receiptBound ≤ 2^61`, no bootstrap log) through `StartCluster.spec`'s pre and `isClusterC`'s
  `#Hfits`; so `Main.spec`/`Run.spec` take `receiptBound GF ≤ 2^61` and `raft_kvdurable_porcupine_safe` is for
  executions of `n < 2^61` steps (was `2^63`).
- **Two isolated `sorry`s on `raft_kvdurable_porcupine_safe`** (`Cluster__start.lean`), both where kvdurable
  does not fit `RestartNode.spec` (both gone in II (u): the spec widened back, the bound derived):
  - `kd_RestartNode_at`: `RestartNode` at a configuration point `a ∈ [max σ.b A, σ.commit]` (the spec
    before II (r)), proved from `RestartNode.spec` at `a = max σ.b A`, `sorry` above. kvdurable restarts
    with `Applied ∈ [first-1, si]` and its storage's `ConfState` is its snapshot's (at `si`), while
    `first - 1 < si` after a `Compact` short of the snapshot (the snapshotter compacts to a random index
    up to the snapshot's); it skips the entries up to `si` (`applyEntry`). So the narrowed spec does not
    apply when `max(first-1, Applied) < si`. Options: undo II (r)'s narrowing and prove I-9 (`runCfg`
    with the configuration point above the delivered log), or change kvdurable's Go (`Applied := si`
    whenever there is a snapshot, or compact to the snapshot when restarting).
  - `kd_confAt_lists_le`: the conf state's four lists total at most `2^62` (II (p)'s scope premise).
    kvdurable knows only `|ids| < 2^61` and `Membership.Valid`, which bounds the total by `3|ids|`
    (raft's `checkInvariants` does not exclude an incoming voter in `LearnersNext`). Options: kvdurable's
    invariant records that ids are replicas' (`allIds`), or `Membership.Valid` carries `LearnersNext ∩
    incoming = ∅`.
- Checks: full `lake build`; `etc/tcb-report.py --check --update` (8 `sorry`s gone, the 2 above new);
  `etc/gen-interface.py etc/api/raft.txt` (no change), `api-check` (0 errors), `etc/gen-init.py --check`;
  `etc/gates.sh`: two stale `lintest` Link docstrings regenerated, 12 stale TCB collections updated
  (stages I-4..II (s); `raft.txt` now lists no `sorry`), new collection `kvdurable.txt` (18 axioms, the
  2 `sorry`s); its `issues` gate still fails on `issues/INDEX.md` (no front matter, from
  `589f3d9583`).

## Durability stage II (r): `newRaft`'s window, `RestartNode` at the applied point (2026-11-02, branch `worktree-agent-newraft`)

Report: `/home/ubuntu/spec-scratch/raft-durability/stageII-r-report.md`.

- **`RestartNode.spec`** (API; reverted in II (u)): the parameter `a` (with `max σ.b A ≤ a ≤ σ.commit`, `confAt γ a m`,
  `nodeConfig ⟨a, m⟩`) is gone; the configuration point is `max σ.b A` (the client's `ConfState`
  is the configuration at the applied index; one above it would have raft re-deliver, and the
  client re-apply, the conf changes in between: `nonissues/raft-applied-above-snapshot-confstate.md`).
  `RestartNode.wp_proof` has no `sorry` left (the `a > max b A` case went with the parameter).
  Clients (kvreconf, kv, the server) take the spec as a hypothesis: unchanged.
- **`newRaft.wp_proof` proved.** The window (from `InitialState` to `appliedTo`): right after
  `InitialState` the view catches up with the attach record (`ownStorage_catchUp`: the floor raised
  to `max b A`, the record's terms certified; `storCaught`), so the storage's reads are sound; the
  struct stays raw (`raftOwn`'s fields, `newLogWithSize`'s `l ↦ lv0`), and the window's callees are
  proved over their bodies on it as private lemmas (`wp_lastIndex_w`, `wp_firstIndex_w`,
  `wp_lastEntryID_w`, `wp_switchToConfig_w` (the follower's arm), `wp_loadState_w`,
  `wp_appliedTo_w`); `newLogWithSize`'s wand seals `ownRaftLog` after `appliedTo`,
  `ownRaftPhysCV_intro` the struct at `Restore`'s configuration. No window variant of a callee's
  spec. `newRaft.wp_proof`'s hypotheses: `lastEntryID`, `switchToConfig`, `loadState`, `appliedTo`
  out; `traceConfChangeEvent`, `ProgressTracker.ConfState`, the three `HardState` getters in
  (`etc/link-lean-first-raft.txt`, `Link.lean` regenerated).
- **Internal statement changes** (`newRaft.spec`, `NewRawNode.spec`): `σ.dt = ∅` in place of "the
  certified terms at most the base" (the catch-up certifies the record's terms, which needs their
  keys fresh); `ConfStateOk csm` (new, `Spec/.../newRaft.lean`): well-formed or empty, no repeats,
  `AutoLeave` only with outgoing voters -- `restoreM … = some cs'` alone admits a conf state with a
  repeated voter, on which `assertConfStatesEquivalent` panics, so the spec was false without it.
  Callers: `setupNode` (empty conf state), `RestartNode` (from `confStateIs`, `memValid`).
- **Builds:** raft's `Linked`/`Results`, kvreconf's, kv's and the server's `Link`/`NodeApiLink`; interfaces regenerated, `api-check` passes. `wp_newRaft` rests on no `sorry`; `wp_RestartNode` still reaches the older ones below it (`node.run`'s callees). `etc/tcb-report.py --check` not run (needs a full build).

## kvdurable's adequacy (2026-11-01, branch `worktree-agent-kvd-adequacy`)

`raft_kvdurable_adequate` (`Proof/.../kvdurable/AdequacyLinked.lean`; from `Main.spec`,
`kvdurable_adequate_of`, `Adequacy.lean`): every real execution of `initialize'(); Main(dir)` from a
fresh state with one thread whose files (the durable extension's, `extLocal durableExt σ.world`) hold
none of the replicas' files in `dir` (`kdFileName dir i`, `i ∈ 1 … 9`), of `n < 2^61` steps (`2^63` until stage II (t)), is not
stuck, has no panicked thread, and the main thread's result is `#()`: porcupine accepts the trace of
the randomized test under reconfigurations, disruptions and crashes with restarts from the files. Over
`durable_init_adequate` (`examples/lib/etcdstart/DurableExt.lean`, the program owns its initial files) at
`durableGF`; kvdurable is a root of `etc/gen-init.py` (`Init.lean`, `PkgTable.lean`; `durable`'s own
root line is gone: kvdurable imports it). It rests on kvreconf's adequacy's axioms plus the durable
extension's trusted model, and on the isolated `sorry`s on kvdurable's path (since stage II (t),
kvdurable's two against `RestartNode.spec`: "Durability stage II (t)"): the report, `spec-scratch/raft-durability/kvd-adequacy-report.md`.

- **New specs and proofs** (kvreconf's, ported, no `sorry`): `copyMap`, `within`, `hashString`,
  `hashMap`, `Model` (`ModelDefs.lean`), `Gen`, `RandomOptions`, `RandomConfig`, `pick`,
  `Cluster.{randomID, randomChange, Reconfigure, Disrupt, randomMember, do, Put, Get, Read}`,
  `Replica.{conf, propose}` (`ReconfAu.lean`, `ClientLemmas.lean`, `DriverLemmas.lean`); and
  kvdurable's own: `Cluster.Stop`, `Cluster.all.specStop`, `Run`, `Main`.
- **The stopper.** `clusterLockInv`'s `Hstops` gains a stopped mode, `(crasher γ ∗ [∗map] curRep) ∨
  …`: `Stop` takes the crasher's token, `all.specStop` (the token excludes every entry's) takes every
  `repStop` out and leaves the fragments and the token in the lock, so no restart is under way (its
  fragment would meet the lock's) and none can start (its token would). `replica.specPin`, `restart`,
  `startNew` and `StartCluster` handle the new disjunct. `Run.spec` returns the crasher's token: the
  crashes' goroutine gives it back through the wait group (`sync.join`'s resource).
- **The allocation** `StartCluster.spec` takes is `Run`'s (`Alloc.lean`, `kd_alloc`: raft's
  `cluster_alloc` with no bootstrap log, `confPolicy`, the store's invariant with the read sequences
  of `freshIds 0`, the snapshot registry, the writer variables, the empty map of the current
  incarnations, the crasher's token, the client's `rkvVal γ kvEmpty`); `Main` allocates the storage
  registry and the files' invariant (`durableFiles_alloc`, the nine files claimed absent:
  `Main.spec`'s premise, the Go comment's "`dir` holds none of the replicas' files").
- **Link**: `etc/gen-link.py --kvdurable` now also resolves lintest's and porcupine's `@`s, imports
  gokv's `ResolveBytes` and assumes `NaInvG` (as `--kvreconf`).

## kvdurable: restart, Crash, StartCluster (2026-11-01, branch `worktree-agent-kvd-restart`)

`Cluster.restart`, `Cluster.Crash` and `StartCluster` proved and linked, with no new `sorry` or axiom;
also `sleep`, `Cluster.all` and `Cluster.random` (kvreconf's, ported), which `Crash` calls. The
kvdurable `Link.lean` builds. The design (approved): `KdNames` gains `cur` (a ghost map from ids to
incarnations) and `crt` (the crasher's `token`). `clusterLockInv` keeps the map's authority at
`c.replicas`. For each started id it holds either `curRep γ id r ∗ repStop … r` (the fragment and
the stopper-and-crasher share of the current incarnation) or `crasher γ`, the token, in the place of
the one being restarted. `Cluster.replica.specPin` (a second spec of `replica`, linked as
`kvdurable_Cluster__replica+Pin`) trades the token for the current incarnation's fragment and
`repStop`. `restart` takes the token and gives it back: its last critical section finds the token in
the id's entry (the fragment excludes a second one) and makes the new incarnation current. `Crash`
takes and returns the token. `StartCluster.spec` takes the read-sequence elements and the empty map
of the current incarnations. The token is the caller's from the allocation of `γ`, like
`γ.r.opn`'s half. The elements cannot be allocated in the proof: their authority is in `rkvInv`,
whose domain is unconstrained. `restart.spec` no longer takes `kdFileInv` (from `repStop`) and
`repStop` (from the lock). `startNew` puts the new incarnation's fragment and `repStop` in the lock.
`wp_auto` unfolds a `token` hypothesis to its model (`notes/perennial-changes.md`); `Crash`'s proof
makes `crasher` locally irreducible. The lent case of `kdFileInv` stays until raft's `RestartNode`
takes `▷ raftState`.

## kvdurable: the start functions (2026-11-01, branch `worktree-agent-kvd-start`)

`Cluster.start` (over `openStorage`'s spec, linked `?` until its proof lands; the bridge
`restartStorage_frozen_prefix`; S1b, `restart_delivered_stored_S1b`, an isolated `sorry` stated as
`RestartNode.spec → RestartNodeS1b.spec`) and `Cluster.startNew` proved and linked
(`StartLemmas.lean`: `kdFile_lend`/`kdFile_return`, `kd_restartAu`, `kdFile_alloc`,
`memLog_take_le`). `kdFileInv` gains a lent case (the durable state and the file's entry out, the
writer's half in their place): `RestartNode`'s update reads `raftState` with no step to take the
invariant's later off (`raftState` is not timeless). `Cluster.restart`, `Cluster.Crash` and `StartCluster`
were blocked by their specs here; the section above has them.

## kvdurable: Cluster.start's helpers (2026-11-01, branch `worktree-agent-kvd-callees`)

Specs and proofs (no `sorry`, no axiom) of the kvdurable functions `Cluster.start` calls besides
`openStorage`/`newReplica`/`decodeState`, and of the send chain its transport runs: `itoa` (`n` in
decimal, `decimalB`), `Cluster.fileOf` (`kdFileName dir id`), `Cluster.config` (`kdCfgOk id st
applied cv`, `Config.lean`: `RestartNode.spec`'s premises on the configuration but `Applied`'s bound,
with `Applied = applied`; `qLogger_isLogger` from `quietLogger`'s four method specs), `Cluster.tick`,
`Cluster.sender` (`sendSpec`, for a started id: `repKnown`), `Cluster.send`, `Cluster.replica`,
`Cluster.deliver`, `Cluster.step`, `Cluster.dropped`, `copyMsg`. All but `itoa`/`fileOf` are kvreconf's
specs and proofs at kvdurable's predicates (`isRep γ vs dir id r`: some incarnation in `c.replicas`,
which may have crashed since: its node is stopped, so it takes nothing and its reports are no-ops).

Vocabulary changes: `isClusterC` records the options (`#Hopts`, `%Ho`: `kdOptsOk o`, `vs =
bootVoters o.Voters`), so `StartCluster.spec` takes `kdOptsOk o` (it had only the voter bounds;
`Cluster.config` needs the window and sizes); `clusterLockInv`'s `Hreps` is over `isRep`;
`Cluster.start.spec` and `Cluster.restart.spec` take `repKnown γ id` (`c.sender(id)` needs it: each
send looks its sender up by `c.replica(id)`; `StartCluster`/`startNew` have it from the lock's
`nextID`, `Crash` from the id it picked).

**The Link** (2026-11-01, branch `worktree-agent-kvd-link`): kvdurable's `Link.lean` is generated by
`etc/gen-link.py --kvdurable` from `etc/link-lean-first-kvdurable.txt`, linking every kvdurable
function with a proof file (71 results, `Replica.persist`'s two among them, and `durable.Write`'s and
`context.WithTimeoutBackground`'s).
The mode is `--kvreconf`'s with the registry `[KdStor GF]`, the local instance `kdStorageModel`, and
the durable extension's section variables (`EXTRA_VARS`: `[HasExt durableExt] [go.IntoValInj
GoString]`). A function's second spec and proof is listed as `<fn>+<S>` (`kvdurable_Replica__persist+Run`:
`Replica.persist.specRun`/`wp_proofRun`, result `Replica.wp_persistRun`), and a caller names it the
same way. Not linked yet, having a spec but no proof file: `Cluster.Crash`, `Cluster.restart`,
`Cluster.start`, `Cluster.startNew`, `StartCluster`, `openStorage`. Add each one's line (callees in
the order of its `wp_proof`'s hypotheses) once its proof exists, then regenerate. `etc/proof_roots.py`
picks the Link up as roots by itself; no TCB collection yet (`etc/tcb-collections/kvdurable.txt`,
roots `^Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvdurable/(Link|Results)\.lean$`: its baseline
needs a full `lake build`).

## kvdurable's raft-independent pieces (2026-10-31, branch `kvdurable-ext-work`)

What kvdurable's adequacy needs that does not wait for raft's node API
(`/home/ubuntu/spec-scratch/raft-durability/survey-adequacy.md`), proved, no `sorry`, no axiom:

- **The `durable` package**: `Proof/.../examples/durable/{Base,Init}.lean` (fact `True`; `Init`
  generated, the package a root of `etc/gen-init.py` until kvdurable is), the specs of the trusted
  `Read`/`Write` (`Spec/.../durable/`: the extension's logically atomic updates on `durableOwn`) and
  their proofs (the trusted model unfolds to the extension's operation); `durableExts_hasExt`
  (`GooseLang/Ext/Durable/Specs.lean`, was an `example`).
- **Per-file ownership**: `GooseLang/Ext/Durable/Files.lean` (`durableFilesInv γ N`, `dfile γ f o`,
  allocation over a list of names chosen at allocation, per-file read/write updates) and the Go
  functions' per-file forms, `Proof/.../durable/Files.lean`.
- **Adequacy with the extensions' start resources**: `examples/lib/etcdstart/AdequacyStart.lean`
  (`init_adequate_start`, any extensions), `examples/lib/etcdstart/DurableExt.lean` (`durableGF`,
  `durable_localStart`, `durable_init_adequate`).
- **kvdurable's codec**: `Proof/.../kvdurable/{Base,Codec}.lean` (`isPkgInit`; the pure encoders,
  decoders, round trips, `encStor_inj`) and the specs and proofs of `putBytes`, `getBytes`, `less`,
  `sortStrings`, `putMap`, `getMap`, `encodeState`, `decodeState` (kvreconf's, ported), `putUint64`,
  `getUint64`, `putIDs`, `getIDs`, `putEntry`, `getEntry`, `putSnapshot`, `getSnapshot`.
  `Codec.lean` holds kvreconf's `putB`/`encMap`/`encState`/`KVsWf`/`KVsOf`: kvdurable's port of
  kvreconf's `Base` must take them from there, not copy them again. An entry's type is written
  sign-extended (`W64 (sint.Z e.Type')`: Go's `uint64` of an `int32`). Debt: `SnapLemmas.lean`'s
  `dfrac_split` (every `DFrac` is a sum of two) belongs to Perennial (no `Proof/Lib`).
- **Not done** (they call raft's `MemoryStorage` or node API): `Storage.encode` and every other
  kvdurable function; kvdurable's `Init`/`PkgTable`/`Link`/adequacy. (`openStorage` proved
  2026-11-01, `Proof/.../kvdurable/openStorage.lean`.)

## examples/raft/kvdurable and the durable node API (2026-10-31, branch `worktree-kvdurable`)

**The example** (`examples/raft/kvdurable`, Goose project `kvdurable`; Code and GeneratedProof build; no
proof yet). kvreconf's store with every application choice at random (snapshots in their own
goroutine, every kind of configuration change, a lossy network, disruptions, read-index reads,
random raft options), made durable. Each replica's raft storage lives in one file of the `durable`
package, written whole by a hand-written encoding (`storage.go`, `encode`/`openStorage`). The
encoding needs no model of `proto.Marshal`, and the restore is exact, entries below the snapshot
included. Replicas crash at random and restart from their files (`Cluster.Crash`/`restart`). The
durability choices raft leaves the application are all random:
- A Ready is written before what needs it when raft needs it (`must`: a snapshot, entries, a new
  term or vote).
- A leader may send first, as etcd does.
- A commit-only hard state, a snapshot or a compaction may be written late or not at all.
- The restart's `Config.Applied` is 0 or in `[log start, snapshot]`, and entries the snapshot
  covers are skipped.

Tests (`go test ./kvdurable`): the storage round trip, Put/Get/Read across restarts of every
replica, and 10 random rounds (porcupine `Ok`, convergence, every durability interaction required
to occur); race-clean in short mode; `cmd/kvdurablecheck -rounds 30 -crash 10ms` passes twice
(before and after the fixes below), with up to ~10 000 crashes a round.
`leaderfirst_test.go`: a Ready at role leader never changes term or vote (48k of them; the variant
checking the role before the Ready fails).

**Two bugs of the example, found by review 1 of the spec candidate, fixed:**
- **B1, compaction past raft's applied index after a restart.** The compaction bound was the
  replicated state's index, which after a restart is the snapshot's, while raft may still be
  handing back entries below it (a size limit splits the first Readys). raft then panics
  ("unexpected error when getting unapplied entries"). Now `run` tracks raft's applied index
  (`rafted`) and compacts up to the lesser.
- **B2, read contexts reused across incarnations.** The read sequence number restarted at 0 in
  each incarnation, so a delayed `MsgReadIndexResp` meant for a crashed incarnation's read could
  answer the next incarnation's read, with the old key at the old index: a stale read. Now one
  counter serves the whole cluster (`readSeqs`).
- **B3, a data race** (found by review 8). `encode` read the hard state back through
  `MemoryStorage.InitialState`, which reads its fields without the lock
  (`issues/raft-memorystorage-initialstate-unlocked.md`, which now cites this), while raft's
  goroutine writes the snapshot field in `Snapshot`. `go test -race -run TestRounds` reported it.
  Now `Storage` shadows `SetHardState` and keeps a copy under the replica's `dmu`.

`examples/raft/kvfile`'s `Encode` (`storage.go:72`) has B3's pattern: it calls
`MemoryStorage.InitialState()` while a node runs. Review 9 flagged it, but `-race` has not
reproduced it, so it is unconfirmed and not fixed here.

None was hit by the plain random tests: B3 only by the race detector, in full rounds. That gives a
measure of what the proof adds.

**Found in raft:** `nonissues/raft-applied-above-snapshot-confstate.md`. `Config.Applied`'s
documentation does not say that `InitialState`'s `ConfState` must be the configuration at
`Applied`. Above a `MemoryStorage`'s snapshot, raft skips the conf changes in between (reproduced:
a node elects itself alone). etcd leaves `Applied` unset.

**The durable node API: a spec candidate, not adopted** (the `spec` skill). It is outside the
repository, `/home/ubuntu/spec-scratch/raft-durability/candidate.md`: candidate 11, one clean
text. Candidates 4-10 and the `spec-reviewer` agent's nine reviews (`review-1.md` to `review-9.md`)
are beside it.

**Stage I, layer 2 (I-5 of `notes/raft-durability-proof-plan.md`, 2026-10-31): the detached
`MemoryStorage`, statements only.** `memStorFresh ms γs c sv` (detached at a compaction point and a
stored snapshot), `memStorAt` (a call's mode: detached, or attached at `J` with the call's bounds),
the generalized attach `memStorInvP_alloc`, `memStorFresh_compacted` at `c' ≤ c`, and the mode `o`
on the `Snapshot`/`ApplySnapshot`/`Compact`/`CreateSnapshot` specs (`InitialState`: detached at any
`c sv`; `NewMemoryStorage`: at `0 memSnapEmpty`). 22 proofs are `sorry` until stage II (the six
`MemoryStorage` proofs, the two lemmas, `memStorage_isStorageP`, `memStorInv_alloc`, and twelve
client wrappers and boots in kvreconf, kv and etcd's server); the list is in the scratch directory,
`stageI-2-worklist.md`. The node-API predicates are not re-keyed yet (I-4).

The user set its shape:
- the Ready hands the client an update it applies when it enters the batch's state (at its
  durable write, or at once);
- the permission to send, and what `Advance` takes, are in that update's post;
- the client owns only the durable part of the node's state;
- raft has no incarnation type and no disk predicate;
- a storage that no node is attached to needs no bounds.

The user then asked for the open questions to be resolved with as few new predicates and as much
locality as possible. The result:
- **New sealed predicates:**
  - `raftState γ id S`: term, vote, and the log from a base, moved only by the Readys' updates;
  - `nodeVacant γ id`: no node of `id` runs; allocation and `Stop` give it, the starts take it;
  - `storFresh K`: a storage key not yet attached.
- **Gone:** `nodeFounder`, `nodeJoin`.
- **Re-keyed** from the node id to the storage key: `nodeAppliedLb`, `snapGiven`, `isStorage`,
  `memStorJ`, and `storDL`, which becomes sealed.
- **Generalized:** `memStorFresh`, which now means a detached `MemoryStorage`. It records its
  compaction point and snapshot, and is consumed at the attach.
- **Unchanged:** the rest of the API, including `Stop`'s precondition, `Step`, `Propose` and
  `nodeRunning`.

Each Ready gives two updates, both from the exact durable state the batch started from, and both
gated by the node's `nodeRunning`:
- *enter* moves the client's `raftState` to the batch's state. Its post holds the messages'
  `sentMsg`, the read states and the driver (so `Advance`'s precondition is unchanged).
- *check* leaves the state unchanged. Its post holds the read states, and the messages at role
  leader (etcd's send-before-write).

The committed-log facts are not gated, because only one node of an id ever runs.

`RestartNode` takes `nodeVacant`, an AU checking that the storage holds the client's current state
(so a stale file fails), a configuration point named by the client (`confAt`), and a detached
storage that it attaches.

Three scope restrictions are to be filed in `notes/decisions.md` when the candidate is adopted:
- `a ≤ commit`;
- a bootstrapped node restarts only once it holds the bootstrap entries;
- a `MemoryStorage` is attached once.

Inside raft's proof, promises move from `Step` to *enter*, and the node table is keyed by the
node object (candidate §7).

The reviews' main findings, in the order they shaped the design:
- **Unbound or stale incarnations are not inert** (review 1). A restart from a stale or concurrent
  state can win with delayed vote grants and commit with delayed acks, without sending anything.
- **`Applied` above the snapshot is unsafe** (review 1). Filed as
  `nonissues/raft-applied-above-snapshot-confstate.md`.
- **The per-node keys are unsound after a restart.** They would let the next incarnation's storage
  compact entries raft still hands back.
- **The restart's configuration is the client's to name** (reviews 2-3). A bootstrapped node
  restarted empty at the bootstrap configuration elects itself alone.
- **Stale updates survive a restart** (review 4), so every output is gated.
- **Two nodes of one id are never harmless** (review 6, reproduced in Go: two leaders of a term in
  memory with a false committed entry, and a panic in `Step`). Hence `nodeVacant` and the
  `nodeRunning` gate, after candidates 7-8 had tried to do without them.
- **`InitialState` has no attached-mode spec** (review 8): the B3 race above.

Unverified lead (review 3): etcd applies the first Ready's bootstrap entries before the WAL save.
A crash in between may restart a one-member cluster at its members' `ConfState` with an empty WAL,
where it could elect itself and commit a different index 1. To confirm with a gofail test before
filing.

## Durability stage II (q): node.run merged, G20 (2026-11-02, branch `worktree-kvdurable`)

- **`node.run` merged** (branch `worktree-agent-noderun`, stage II (n): `node.run.wp_proof` proved, `node.Stop`
  by option (c), `/home/ubuntu/spec-scratch/raft-durability/stageII-n-report.md`) and adapted to stage II (m):
  `runMid_head`'s `durRest_congr` at `hlb := hb`, `staleOk`'s `Hhlb`/`Hphl` into `ownRawNodeIdle_ready`, the
  hand-out's `ReadyFacts` into `readyCut`. `node.run.wp_proof`'s `sorry` is gone from the baseline.
- **G20, entry types**: `CCDecodes ty bs` gained a last conjunct `uint.Z ty ≤ 2`, so every entry's record
  (`propDataIs`, both branches; `BootWf`) says its type is raft's. Go raft appends a `MsgProp` entry of any
  type (`stepLeader` only looks for types 1 and 2); the specs never hand it one: `node.Step` takes only messages
  raft sent (`stepIn` needs `sentMsg`), `Propose` builds type 0, `ProposeConfChange` 1 or 2, raft's fillers
  0 or 2. Not a Go bug (raft is type-agnostic), no issue filed. New lemmas `propDataIs_ty`, `isEntryR_ty`,
  `logRecs_ty` (`Protocol/Ghost`); the hand-out reads it off the node's log records
  (`ownRaftGhost_storedRecs_keep`), `ReadyFacts` gained a first conjunct `∀ e ∈ es, uint.Z e.Type' ≤ 2`
  (`readyFacts_of`'s new premise `Hty`), `ReadyRestFacts` a last one in each branch, and the law
  `readyRest_ents_type` (`InvNode`). The data-length half of kvdurable's `EntWf` is the client's (`entsRO`).
  Report: `/home/ubuntu/spec-scratch/raft-durability/stageII-q-report.md`.

## Durability stage II (m): the three gaps, the `Ready` facts (2026-11-02, branch `worktree-kvdurable`)

- **`prevHardSt`'s record below the node's hard state** (`PhsOk rs s`, a pure conjunct of
  `ownRawNode`/`ownRawNodeIdle`/`ownRawNodeReady`): `HsLe rs.phs (hsOf s)` and `HsLe rs.hlb (hsOf s)`
  (term and commit not above, a vote kept at its term), `rs.phs.Commit < offsetInProgress` unless a
  snapshot other than the lent one is pending, and `rs.phs.Commit` below every such snapshot. Steps
  keep it through `GMode.StepOut.voteLe` (new: `StepC.voteLe`/`StepR.voteLe`, the model's term never
  back and a vote never taken back within a term, `PCanVote`), the commit index's monotonicity and
  `offsetInProgress` (back only by a truncation past the commit index); the tick specs' `%Hcm` gained the
  `PVoteLe`; `applyCCOkC_voteLe`. Closes gap 1 (`readyWithoutAccept`, empty hard state) and, with
  `RNState.hlb` (new field) raised by `ownRawNodeReady_abandon_keep` and `ownRawNodeIdle`'s new
  `hsOf s = hsZero ∨ hsOf s = rs.phs` (`HasReady`'s test), gap 2 (`ownRawNodeIdle_ready`, premises
  `phsNext rs.phs hrd = rs.hlb`, `HsLe rs.phs rs.hlb`, carried by `node.run`'s `staleOk`).
- **`r.msgs` never self-addressed** (gap 3): `ownRaftPhys`'s `HmsgsAA_ok` is now `QOk id t msgs msgsAA`
  (`AAMsgOk` of `msgsAfterAppend`, `To ≠ id` of `msgs`); `ownRaftPhysC_msgs` takes the new message's
  `To ≠ id` (`raft.send`'s panic branch).
- **The `Ready` facts** (kvdurable's G4, G7–G10, G14, G17): `ReadyFacts D p p' d ce es L`, proved at the cut
  (`ownRawNodeReady_handout`'s post, `readyFacts_of` from `durTie`, `PersistCut`, `PhsOk`), carried by
  `readyCut` (new arguments `d ce p`; `node.run` must pass the hand-out's fact), turned into the client's
  `ReadyRestFacts st ce es h L` in `readyRecv_open`, a new last conjunct of `readyRest`, with laws in
  `InvNode` (`readyRest_commit_mono`, `readyRest_snap`, `readyRest_commit_le_last`, `readyRest_ents_start`,
  `readyRest_delivered_le_commit`, `readyRest_durable_has_delivered`, `readyRest_ents_above_commit`) in
  kvdurable's statements, but G7's lower bound is the hard state's commit index (`st.hardState.Commit'`):
  the durable state's (`st.durable.commit`) is not raft's to give after a restart that stored a lower commit
  (`StorageHolds`' `σ.commit ≤ S.commit`). G21: `softStateIs_ne_null` (`softStateIs (some _)` now records
  `p ≠ null`).
- G20 and `node.run`'s adaptation, not done here: done in stage II (q) (the section above).

## Durability stage II (i): durTie tied to the storage (2026-11-01, branch `worktree-kvdurable`)

- `durTie γ rs s` (InvRawnode) is now `DurFull rs.dur (fp ++ s.logst.stored) ∧ rs.dur.base ≤ prev`. It holds
  unless a snapshot other than the lent one is pending. Every step keeps it:
  - congruence over `dur`/`slent`/`snap`/`prev`/`stored`;
  - a restore makes it vacuous, `durTie_vac`;
  - the lent snapshot's acknowledgement keeps it, `durTie_ack`;
  - a `Ready` re-establishes it with `durFull_cut`, from `PersistCut`, which `ownRawNodeReady` now records as
    `%Hpst`.
- All 16 G2 step sites are proved; `acceptReady` and `Bootstrap` are re-proved.
- `readyMsgs_sent` is a raft law in `InvNode.lean`; the three client copies are gone.
- Open, in this order:
  - fix C: `RNState.bw`, `pendingRel` behind `durFrags`, the hand-out as the cut, `readyWithoutAccept`,
    `ownRawNodeIdle_ready`, `node.run`, and `RawNode.Ready.spec` restated on `readyGot`'s shape (approved);
  - the receive's facts G4, G7–G10, G14, G17, G20, G21.
- Plan: `/home/ubuntu/spec-scratch/raft-durability/stageII-i-report.md`.

## Durability stage I, layer 1: the protocol ghost state (2026-10-31, branch `worktree-kvdurable`)

`notes/raft-durability-proof-plan.md`, I-1, as amended by its review 1 (R2-R9). Statements only:
every proof that no longer compiles, and every new or restated lemma, is `sorry` with the marker
`-- PORT(durability stage II)`; the worklist is
`/home/ubuntu/spec-scratch/raft-durability/stageI-1-worklist.md` (outside the repository).

- **New vocabulary.** `Protocol/RaftState.lean` (pure, importable): `RaftState` (term, vote,
  base, entries, commit), `RaftState.init/last/next/entsFrom`, `appendEnts`, `DurFull`.
  `RaftNames.reSlot` (default `∅`): each node's slot names (virtual maps, queue, generation).
- **`Protocol/GhostState.lean`:** `DurMaps`, `Prom`, `virt`, `PromFresh(s)`, `durFrags`,
  `promNeed`/`promJust`/`promsJust`, `promFrag`, `OutPend`/`outMsgOk` (R7, R9), `EvsOk`,
  `durPers`, `durShares`, `ledgerKey`/`ledgerCamps` (R6), `slotN`/`slotBody`/`slotInv` (R2),
  `slotLive`/`slotFree`/`pendBatch` (R8), `ownDurGhost`, `raftIdSlot`. `ownLogGhost` takes the
  virtual maps `W` (no promise authority in it any more); `ownRaftGhost` holds the slot, its half
  of the virtual maps, the pending list and `outMsgOk` outbox. `matchedOk` takes the node and its
  full prefix (R3), `campOwn` the virtual campaign map, `dynEnv` lost its candidate record (R5).
- **`Protocol/Enter.lean` (new):** `ownRaftGhost_cut`, `raft_enter`, `raft_restart`,
  `raft_start_boot`, `raft_stop`, R4's `durPers_restart_commit`/`_acks`, `restartP`.
  `ownRaftGhost_leader_outbox` (R9) is in `GhostState`.
- **Restated:** the `ownLogGhost_*` family (the `W` argument; `_ack`/`_vote`/`_campaign` produce
  pending promises), `vote_excl`, `ownLogGhost_ack_agree`, `ownLogGhost_ack_le`/`not_doomed`/
  `hbAck`/`hbResp`, `ownRaftGhost_rd(R)`, the four step lemmas that became fancy updates
  (`heartbeat`, `app_accept`, `snap_fastfwd`, `snap_restore`), `heartbeat_commit_le_last` (a fancy
  update), `step_campaign` (no `isCampK` output), `ownRaftGhostR` (no candidate conjunct) and
  `_env`, `ownRaftGhost_outbox` (wands), the allocation lemmas (`ownDurGhost` at `RaftState.init`
  and `raftIdSlot` per node) and `raft_dyn_alloc(_boot)`.
- Deviations from the plan's text are listed in the worklist's header.

## The snapshot sorries, first round (2026-10-31, branch `snap-sorries`)

`notes/raft-unified-plan.md`'s "Repair: snapshot sorries", as found in
`notes/snapshot-sorries-plan.md`. Proved: #1 `rn_ready_recv`'s snapshot `Ready` (`rnBusyS` carries
the snapshot's facts, a change inside the exported node contract, for the user to approve), #2
`rnApplyTok_recv`'s snapshot payload, #6 the node contract's snapshot `Advance` clause (the view
at the snapshot the voters', D3), #9 `EtcdServer.snapshot` (`SnapCert.lean`: the snapshot
registered in the cluster's registry, `srv_snap_make`, then `CreateSnapshot`,
`wp_srv_createSnapshot`); #10 gone (`SnapTakeProof.lean` deleted). `snapshot.spec` and
`snapshotIfNeededAndCompactRaftLog.spec` (then `specFull`) take `0 < ai`, fewer than `2^61` voters, `ep.confState`
the voters' (`epCsCfg`) and the entry at `ai` of term `at'` (`srvFrozenTerm`). Proved too: #11 (`applyAll` calls the snapshot spec, the former `specFull`; the no-snapshot spec and its
`sorry` gone; S1-S7 as in the plan file's "#11 progress"; `releaseOk` and `walSaveOk` from the
exported results' `storage.diskOk`). Proved too: #3 (`raftNode.start`'s snapshot `Ready`:
`SaveSnap`, `Save`, `Sync`, `ApplySnapshot`, `Append`, `Advance`'s snapshot clause, `rnApSnap` on
`applyc`; the two-receive notify `NotifyC2.lean`; `notes/decisions.md`, "The raft loop's snapshot
`Ready`"). Left: #7/#8 (the apply side's two receives; with auth on, an `applySnapshot` spec in the
mode `on`). For #7's merge branch, raft's driver now carries its hard state's commit witness in
snapshot mode too (`nodeDriver_hardStateCommitted`, a new API law; `notes/decisions.md`, "The
driver's hard-state witness after a snapshot `Ready`"); the server's `rnRtOk` over it is in progress
(branch `snap-rt`, merged). #7's merge branch (auth off) is proved behind the fork's index guard
(`goose-lean-snapguard`) up to two named holes, `mergedCreate_window` (proved 2026-11-02, branch
`snap-window`, over the writer's laws `txn.kvWriter_keyObs` and `txn.kvWriter_noCmp`, proved
2026-11-02 by M2's item 37 over the writer's pin, branch `m2-item37`) and `merged_image` (proved 2026-11-02 with compaction off, below);
the mode-on branch is open (a design question). **`merged_image` proved with compaction off** (2026-11-02, branch `merged-image`, the user's approval; `notes/decisions.md`, "`merged_image` is false with compaction on"): as stated it was false with compaction on (`Meta`'s `scheduledCompactRev` in the snapshot), so it takes `E.cmp = false`; the fresh start's raft names from `isServer` (`srvRaftLogInv_fresh`); the compaction-mode side is `merged_image_cmp`, a named `sorry` (SNAPSHOT-SORRY #7-cmp), **false as stated**, on which the compaction-mode results rest (`compactkv`, `m2`'s `etcd_compacted_safe`, `cachekv`); its repair in place (`keyImageM γk.cmp`) is a stage of its own with #7-on's (`notes/merged-image-plan.md`). **#7-cmp Freeze (2026-11-02, branch `image-cmp`, the user's approval; `notes/image-cmp-plan.md`, `notes/decisions.md`)**: the image certificate by the mode, in place: `imageAt`'s key view `∃ r, keyImageM γk.cmp (kvModel γk A) r D ∧ r.crev = crevOf γk A`, `dbImage` with the receipt `⧖ (logCh …)`, `NoDelPutAt` dropped, `kvApplied` with `x.crev = crevOf γk A`, `CrevPermitLaw` proved (`crevOf_permit`), `snapRecv_image` returning the records, receipt and permits; `merged_image` one lemma for both modes, `merged_image_cmp` (false) gone. The one `sorry` left is `SnapSendBranch.srvBeSnapOk_cmpRecs` (SNAPSHOT-SORRY #7-cmp, true of Go): the sender's observation of the compaction records in compaction mode, which needs mvcc tracking of the records and a restated `backend.Snapshot` (F2, its own stage). The restart readers' compaction-mode receipt is marked RESTART-RCPT. **F2 drafted and reviewed (2026-11-02, `notes/image-cmp-f2-plan.md`, `ImageCmpF2Draft.lean`), awaiting the user**: a restated `backend.Snapshot` axiom (`specF2`: the observation also gets exact halves of the physical non-hook view and of `Meta`'s compaction keys, the post their values) and mvcc's tracking (`cmpTrack`: the cut, the records, a job cursor at a whole revision, a physical `schedHalf` tie to the apply thread's revision); the review's open points are where the observation finds the tracking before a writer registers after a restore, and the writer's log in it. **#8's J1b done (2026-10-31, branch `snap-j1b`)**: the snapshot path's spatial resources (`srvSnapOwn`: the counter's authority, the `E.RD`/`lgMu` stocks, the backend's stop channels and `bOpen ½`, the alarm store's `Get` with `Tal`) from `NewServer` through `applyStart` into `applyRes`, passed through `applyAll` (its spec and `specOn` changed, the user's (A)); `trLive` already in `srvApRes`. Since 2026-11-01 (the user's decision) also `srvKVCloser` and the backend file's `pathOwn`, moved into `NewServer`'s built part (`NewServer.spec`/`specM`/`specCompact` lose the two conjuncts; `notes/decisions.md`, "D22 J1b"). `os.Rename` restated (J8a's item 5, the user's approval): on success the program keeps `pathOwn dst` (the backend's path), no longer `pathOwn src`; `OpenSnapshotBackend.spec`, `snapWalkPost` and `srvSnapApplied` (a new `bp`, the backend path) follow (`notes/decisions.md`, "`os.Rename` keeps the destination's entry"). **#7's merge branch proved (S1, 2026-10-31, branch `snap-s1`)** over the fork's index guard
(`notes/decisions.md`, "The merged snapshot's index guard", "`applyAll`'s merge branch (S1)"): in
mode off its `sorry` is replaced by two named holes for S2 in `SnapSendBranch.lean`,
`mergedCreate_window` (the commit and snapshot window of `createMergedSnapshotMessage`) and
`merged_image` (the merged image at `ai'`); in mode on, besides these, the image itself stays open
(`sorry -- SNAPSHOT-SORRY #7-on`: `srvNet`'s image is the mode-off model); the user chose one image
per cluster in the cluster's mode, done after the durability work (`notes/decisions.md`, "The merged
snapshot's image with auth on").

**The WAL contract repaired** (2026-10-31, `notes/axiom-review/savesnap.md`, the user's decisions;
`notes/decisions.md`, "The WAL's readiness and one disk premise"): `rnNewStorageOk`, a premise of
every exported result over the server, was false (any WAL, nil included; no token excluding a write
after `Close`). Now over a WAL `bootstrap` read (`walReady`), with the WAL's open token keyed by the
WAL (`storage.walOpen`, `bootOk`'s), split between the raft loop and the apply thread and joined
back for `onStop`'s `Close`; `isRNWal`'s `SaveSnap` over a well-formed snapshot (no axiom); the
exported results take one disk premise, `storage.diskOk` (`dbOpensOk`, `snapOpensOk`, `walSaveOk`,
`walCloseOk`) in place of `dbOpensOk`. The trust base is unchanged (769 axioms, 14 `sorry`s).

**A batch's raft term made real** (2026-10-31, branch `snap-rt`): `rnRtOk γ t n`, `True` since
2026-10-27, is again `t = 0` or `∃ c, committedAtTerm γ.node.cl srvClusterN t c ∗ ⌜n ≤ uint.Z c⌝`
(`InvRaftNode.lean`), proved where `raftNode.start` builds both payloads (`rn_rtOk_busyN`,
`rn_rtOk_busyS`, over `rn_rtOk_st`: the busy driver after the `Ready`, through the node API's
`nodeDriver_hardStateCommitted`, at `prevHardSt` `p'`; the loop invariant's `uint.Z rt = 0 ∨ rt =
p.Term'` was already the tie, unchanged). Rests on `nodeDriver_hardStateCommitted`, which lands
with branch `snap-sorries` (not committed on `snap-rt`: it does not build alone). `applyAll`, its
consumer, untouched.

## The backend for the auth split (2026-11-01, branch `backend-auth-split`; decisions 1 and 3 applied)

`notes/backend-auth-split-plan.md`, "Freeze" and "The user's decisions on the Freeze's questions".
Applied: decision 1 (a held `readTx` records that its interval is live; `readTx.UnsafeRange` takes
no open share; `guarded_RLock`; `Close.spec`'s docstring); decision 3's untrusted part, option (b):
`rbOwnIn` is a ghost idle token, per-bucket elements of a ghost map under `γ.rbk` (contents and a
pending flag) over the pure domain `γ.rbD`, not tied to the readers' model (`InvBackend.lean`,
laws in `TrackedLemmas.lean`); `rbOwn = rbPart ⊤`; the four batch writers take their bucket's part
only; `Unlock` takes any part and returns it idle (`Unlock.bare`, `UnlockBare.lean`, the old
statement); `rbSide` sealed and `rbSide_idle` private, so only `Unlock` clears a flag (gated since stage 1 of the apply: `etc/import-all-check.py`). Held for the trusted step: the readers' axioms taking `rbOwnIn`, `New`/`OpenBackend`
giving the idle token, `premise_buckets`' consumer (`AuthSplitDraft.lean`).
Also applied: `restModel_memIdOk` (`RestMemId.lean`, Q1's strong `membersDecode`: the members'
ids are their keys along the log). The revised trusted restatements (revision 4: the user's
decisions of 2026-11-02, §2–§12 in full, §18 `memBoot` with `ccMemberAt`, the `import all` gate) are
approved (revision 4.3, 2026-11-02); being applied in stages. Later stage:
option (a), the read model over the tracked hook buckets (the plan note).

**Stage 1 of the apply (2026-11-02): the foundations**, no axiom's text changed, no caller of the
restated axioms touched. The reader pool in the backend (`RdPool.lean`: `backend.rdPool`,
`rdLoan`, `rdPool_init`, `rdTok_borrow`/`rdTok_giveBack`, `reader_RLock`/`reader_RUnlock`,
`rdPoolN := 2 ^ 28`, `rdStockN`, `rdStock`, `bkRPool`, `bOpen_one_pool`, `bkRPool_intro`,
`newPost_pool`/`newPostP`, `newPostK_pool`/`newPostKP`). `newPostKP` holds `rdPool`, not
`bkRPool`: `newPostK` has no open token (its `K γ` took `bFresh γ`), so the snapshot path builds
`bkRPool` where it gets `bOpen γ 1` back (`bOpen_one_pool`, `bkRPool_intro`), as it splits the
readers' shares today (`SnapApplyWalk.lean`). The membership vocabulary (`InvRest.lean`:
`membership.memberBkts`, `clusterBkts`, `membersDecode` and its five laws; `RestMemId.lean`:
`membersDecode_restModel`, `memIdOk_memBoot`, `restModel_memIdOk'`), §18's `memBoot` with
`ccMemberAt` (trusted, approved), the bucket infos `mvcc.alarmBI`/`authBI`/`authUsersBI`/
`authRolesBI` (`InvStore.lean`), and Q6's gate: `etc/api/backend.txt` (57 importable modules,
with `RdPool`) and `etc/import-all-check.py` (`etc/import-all.txt`), in `etc/gates.sh` and CI.

**Stage 2 of the apply (2026-11-02): the untrusted plumbing**, no axiom's text changed. The stock:
mvcc's `New`/`NewStore`/`newWatchableStore`/`Restore` and the server's boot take and count the
backend's stock `backend.rdStockN` (irreducible, `rdStockN_val`; `mvcc.nReaders := rdStockN`), so
the pool's slots come off (`newPost_pool` at `NewServer`, `newPostK_pool` on the snapshot path).
The bound: `isServer` holds `threadBound GF ≤ backend.rdPoolN` (`isServer_rdPoolN`), `NewServer`'s
premise written so. The pool: `srvBeOwn` holds `srvBeRO d` and `backend.bkRPool` of the current
backend (the apply thread's, through `srvApplyKV`); on the snapshot path the new backend's is built
by `bkRPool_intro` and the old one's shares go to its `Close`. The token: `applyConfChange`,
`applySnapshot.specSnap`, `NewServer` (and the examples' `newServer`, `NewMember`, and since the
merge of lean's item 37 `BuildServer`'s three specs) take
`threadTok` and give it back; the apply thread's is `srvGoRes`'s. `applyConfChange.spec` takes
`membersDecode rs.bk` (Q) and `bkRPool` (discharged in `EtcdServer.apply` by
`membersDecode_restModel` and `srvApplyKV(On)_ua_rt_pool`).

**Stage 3 of the apply (2026-11-02): the trusted restatements and their callers.** Applied as
approved (revision 4.3): §1 `MustReadMembersFromBackend`, §2 `RaftCluster.Recover` (and
`memBucketsOk`'s docstring, strong form), §3 `SetBackend`, §4 `MustSaveMemberToBackend`, §5
`MustDeleteMemberFromBackend`, §6 `NewAlarmStore`, §7 `AlarmStore.restore`, §8 `NewLessor` and
`lessorApplyOk`, §9 `lessor.Recover`, §10 `NewAuthStore` and `authRecoverOk`, §16 `srvRestOwn`
(the cluster's buckets idle, the others a part, `memIdOk`; `memIdOk` moved to `InvRest.lean`) and
`clusterApplyOk`'s docstring, §17's UTF-8 sentence; the proved §11-12 (`AlarmStore.Recover`,
`restoreAlarms`, no error arm). `bootOk`'s backend facts gained the table's alarm and auth entries
(`d.P.has mvcc.alarmBI`, `authBI`, `authUsersBI`, `authRolesBI`: item E's boot fact, which the
draft names but does not spell out); `srvSnapRO` the alarm entry. Untrusted consequences: mvcc's
`kbRb` is the `Lease` bucket's part (`bt_leaseDel` over `batchLocked_rbPart`), the revocation lens
(`srvRestOwnH_lens_revoke`) and its consumers (`revokeClause_of_lessorInv`,
`isApplyLessor_of_lessorInv`, `Results.lean`'s `lessor_apply_contract`) give back at buckets
agreeing off `lease`; `applyConfChange.spec` takes `srvBeRO d` (from `srvApplyKV(On)_ua_rt_pool`);
`snapWalkPost` and `snap_srvRest` hold the new backend's buckets as `srvRestOwn`'s two parts; the
snapshot observation (`snapObs_window`, `srvBeSnapOk_window`) takes them and agrees part by part.

**Stage 4 of the apply (2026-11-02): §19.** `common.bootPremise` asks `bootstrapContract` only for
configurations whose initial cluster's names are valid UTF-8 (`utf8Valid` of every key of
`U.initMap`; the approved text). `newServer`'s two specs, `NewMember`, `StartMember` and
`BuildServer.spec` take the cluster map's keys valid, `StartServer`/`StartCompactingServer`
`utf8Valid name`; every example's `Main` discharges it for its ASCII names (`decide`,
`common.utf8Keys_empty`/`utf8Keys_insert`): no closed result's statement changed.

**The apply step is complete** (revision 4.3 in full). No axiom added or removed; the restated
axioms' statements changed (§1-§10); the trusted definitions `memBoot`, `srvRestOwn`, `bootOk`
(its `%Hbe` table entries, `clusterApplyOk`/`lessorApplyOk`/`authRecoverOk`) and `bootPremise`
changed as approved; the item E boot fact (`bootOk`'s four `%Hbe` table conjuncts) and landing
approved by the user (2026-11-02). Lands as the merge of lean `b089f226ea` into the branch. Checks
at that merge: `lake build`; `etc/tcb-report.py --check` (781 axioms, 9 sorries, the baseline,
identical to lean's: the branch adds or removes none); every collection but v3rpc (whose 7 new
names, `leaseTimeToLive.wp_proof`, `lessor.Renew.wp_proof`, ..., are all lean's); bounds; api-check
and `gen-interface --check --layout` for `backend` and `raft`; `import-all-check`; `gen-link` for
every mode (the two lintest docstring diffs are lean's); the gates (failing only on lean's own
three: v3rpc, the lintest links, `issues/INDEX.md`).

## The lease results' sources in a `NewServer`-built server (2026-11-02, branch `lease-src`; frozen and proved)

Follow-on 1 of the lessor/auth list (`notes/lease-src-plan.md`; decisions entry "The lessor's
reader slots as a pool"). The lease discharges' premises now come from what a server built with
`NewServer` and started has:
- **Reader slots as a pool.** `NewServer`'s posts export `lease.lessorRdPool E.γ.leases` (a
  Perennial thread pool of `NewLessor`'s spare `lessorRdOf` slots, `RdPool.lean`). The lease
  checks, the entry points (`LeaseTimeToLive`, `LeaseLeases`, `LeaseRenew`), `lessor.Leases` and the
  axioms `leaseTimeToLive` and `lessor.Renew` (restated, the user's Freeze) take the pool and the
  caller's `threadTok`, and borrow a slot around each lessor call.
- **`srvAuthLeaseLb`** (`LeaseSrc.lean`, `srvAuthLeaseLb_of_server`): with auth off, from the read
  view's exact store triples; with auth on, from `srvAuthLb`, whose `authStoreLbM` now carries the
  lease checks' methods (`isAuthStoreLeaseLb_of_authInv`, over the new
  `IsAdminPermitted.specLb`, proved in `auth/FreshAdmin.lean`, linked as `auth_admin_permitted_lb`).
- **Registration.** `v3rpc.Server.spec` registers the Lease service (`leaseRegs`, `leaseSReg`, the
  `quotaLeaseServer`/`leaseServer` facts); `etcdserverpbDescs`/`svcDescsOk` state its methods exactly.

Open: the closed client example (next stage); **F4**: the grpc model gives a served lease call no
`threadTok` of its own (the run goroutine's in `grpcHandlerOk` is the likely source), needed when
the served handlers are linked to the entry points.

## The lease keep-alive entry point (2026-11-01, branch `lease-renew`; frozen and proved)

`EtcdServer.LeaseRenew` is translated and proved (`Proof/.../etcdserver/EtcdServer__LeaseRenew.lean`,
linked): on `nil`, the last key check's verdict (`leaseCheckFrom` with `leaseKeysVerdictFrom
.write`) at the caller's context; on an error, an `applyErrIs` error. Over five contracts the user
approved (`notes/decisions.md`, "The lease keep-alive entry point"): `lessor.Renew`,
`ensureLeadership`, `waitAppliedIndex`, `waitLeader`, `leasehttp.RenewHTTP`, and leasehttp's
`LeasePrefix_init`. Open:
- **`peerRt`**: a premise of the spec (a `*http.Transport` in the field); `NewServer`'s contract
  must state it before v3rpc's `LeaseKeepAlive` can call `LeaseRenew`.
- **`r.tickMu`'s reader slots** (C2's assumption): a pool, as `lgMu`'s, would remove it.
- **C1 and lease grants**: `ckptEffectsOk` covers `Renew`'s checkpointer proposal, unexercised
  while `srvGrantGuard` is `False`. (Closed 2026-11-12: `cp` is nil since stage B3, and
  `ckptEffectsOk` is deleted.)
- **`nonissues/etcd-lease-renew-keys-follower-lag.md`**: a candidate, not yet reproduced.
- **Three `threadBound` premises** (`LeaseRenew.spec`, C1, C2) raised the bounds baseline by 3
  (the user's choice); they go in the lease package's bounds stage.

## The lease checks' revision re-check (2026-11-01, branch `lease-revcheck`; not stated)

`notes/lease-revcheck-plan.md`, item 3 of the lessor/auth list. The specs stay `lean`'s: a stated
re-check is either false or vacuous. The first form proposed, revisions strictly increasing along
the auth history, is false in Go: `AuthEnable` keeps the revision and `Recover` installs the
backend's. A post with only the two reads' states (`i ≤ j`, both of revision `rev`) follows from
the first read (the spec review). A useful form would bound every key verdict by the end read's
state, and it would still be weak. `checkLeaseRenew.spec`'s margin now says why: the cache lags the
published revision, and Go is protected by `isOpPermitted`'s token-revision check. No new axioms or
sorries.



## The lease read entry points (2026-11-01, branch `lease-read`; frozen and proved)

`notes/lease-read-plan.md`. `EtcdServer.LeaseTimeToLive` and `EtcdServer.LeaseLeases` are proved,
the read-side rows of the lessor/auth list. `LeaseTimeToLive`: `requireAuthInfo`, the key check
`checkLeaseTimeToLive` (with `Keys`), the trust-boundary contract `EtcdServer.leaseTimeToLive`
(names-only: a fresh response with a header, or an `applyErrIs` error; nothing of the lease, so the
TOCTOU is the spec's stated gap, `issues/etcd-lease-timetolive-keys-toctou.md`; its peers
assumption, `issues/etcd-leasehttp-timetolive-nil-response-panic.md`, new), and the revision
re-check (its verdict not stated). `LeaseLeases`: `lessor.Leases` (proved: read-locked
`unsafeLeases`, sorted by `leasesByExpiry` over `sort.«Sort».wp_anyLess`, a `Less` that
answers anything (an axiom until 2026-11-21; now proved, `Proof/sort/SortAnyLessLinked.lean`),
`notes/perennial-changes.md`), `checkLeaseLeases` at the listing's index, the `LeaseStatus` loop
and `newHeader`. The lessor's model grew: `isLeaseObj` holds the lease's `expiryMu` guard and a pool
of its reader slots (`Lease.Remaining`, proved), and `lessorMu` the persistent receipt `⧖ |M|`
(raised by `Grant`), so the lease map is shorter than the execution: `Leases.spec` and
`LeaseLeases.spec` take `receiptBound GF ≤ 2^62` (the sort's bound; `notes/decisions.md`).
`newHeader.spec` holds in either auth mode. Two new axioms (771 axioms and 15 sorries in the
baseline), the `server` collection's baseline updated; no other collection reaches the new entry points
(nothing calls them yet: the gRPC lease server is not linked).

## LeaseRevoke through the apply chain (2026-10-31, branch `lease-revoke`; frozen at `46726f0b33`, proved)

`notes/lease-revoke-plan.md`. Scope: the apply chain (the server's `plainCover`, rest model and
entry point stay out, L3c/L4). `lease.lessor.Revoke.spec` is restated at its actual deletions
(`mvcc.leaseDels`, re-proved; `notes/decisions.md`). The backend's `LeaseRevoke` is no longer
vacuous: `backendStep .leaseRevoke` is the lease's deletions committed (`apply.revokeLog`), the
not-found case `ErrLeaseNotFound`; the auth layer's `checkLeasePuts` gives the lease's class
(`reqLeaseClass .leaseRevoke`, `leaseKeysClass`); the corrupt, capped and quota layers pass it on.
`apply/Results.lean`'s `chain_revoke` states it through the uber-applier's chain, with the rest
after it (`revokeResAfter`: `E.RO` at `restRevoke`). `isApplyLessor` takes `RO`, and its `Revoke`
clause (`revokeClause`) is derived of the real lessor (`apply.revokeClause_of_lessorInv`). The
server builds it (`NewServer`, the snapshot path's `snap_isApplyLessor`) from the store watchable,
its hook and a lens over its rest resource (`srvRestOwnH_lens_revoke`), which needs a new boot fact,
`mvcc.leaseParams d.P` (`bootOk`; a named premise `hlp` of `applySnapshot.specSnap`; the user's
choice, `notes/decisions.md`). `lease.rdAt` (the range deleter held, `lease/RangeDeleter.lean`)
and `txn.kvWriter_open` moved to their packages. No new axiom or `sorry` (769 axioms, 16 sorries,
as before); the nine collections over the server (authkv, cachekv, k8setcd3, linkv3p, linkvtxn, m2,
putget, putget3, watchkv) now reach `lessor.Revoke`'s two trust-boundary axioms,
`schema.UnsafeDeleteLease` and `sort.StringSlice.Sort` (their baselines updated).

Found: `lease.lessor.Recover`'s axiom is false about `le.rd` (Go stores the new deleter, the model
keeps the old one; a Go test shows `Revoke` calls `Recover`'s; `notes/audit.md`), the fix deferred
to L3c (the user's choice: the range deleter a premise). Open: nothing gives `rdAt` yet (mvcc's
constructors give the deleter's contract at their own names only; L3c), so no server result
reaches a revocation; `rqOk .leaseRevoke` stays `False` (the dispatch's KV path excludes it).

## Perennial pin `c4a24e323` (2026-11-01)

`errors.Is.spec` and `errors.is.spec` take the tree's method specs as relations
(`errorWalkTree S I U target`) and return an answer of Go's walk (`IsWalk`); `isWalk_det` for exact
relations. `errorIsTree S M` is the over-approximating instance, unchanged in meaning (the axioms
stated over it, `Spec/errors/IsDeadlineExceeded.lean`, `IsCtxErr`, ..., mean what they did).
`errors.wp_Is_tree` gives the old postcondition, which this repository's `errors.Is.spec` restates.
`errorIsTree_of_walk` takes `errors.Assumptions` though its proof does not use it (Perennial's
section variable), so `applyErrIs_tree` does too.

## The lease keep-alive stream at the gRPC level (2026-11-01, branch `lease-keepalive`; frozen and proved)

Item 6's second stage (`notes/lease-keepalive-plan.md`, K1-K7, frozen by the user).
- **The wire model, shared** (K2): `LeaseKeepAliveMsg.lean` (moved out of the client's `InvLessor`):
  a request's model `KaReqM` is its `ID` plus two ghost bounds, `nb` (the auth store's published
  index) and `mb` (the lessor's history index), as watch's create `bound`. The client sends them at
  `0` (`kaUpZero`, in `leaseKAStreamOk` and the lessor's specs).
- **`LeaseServer.leaseKeepAlive`** (the loop) and **`LeaseServer.LeaseKeepAlive`** (the handler: the
  loop on a goroutine, an SPSC error channel, a `select` with the context's `Done`) are proved over
  `raftLeaseRenew s E γl S'` (`InvLeaseKeepAlive.lean`). The `j`th response answers the `j`th
  request; unless its TTL is `0` it carries the key check's verdict at the request's bounds for the
  stream's token (`kaStreamSpec`, `kaDn`, `leaseCheckT`). `leaseServerAt` gained the logger.
- **The discharge** `raftLeaseRenew_of_server` (`ServerLeaseRead.lean`, linked in `Results.lean` as
  `raftLeaseRenew_server`) is at `S' := E.RD ∗ lessorRdOf γl ∗ threadTok ∗ srvLgReader s ∗
  srvReadReader s γr`, with `srvPeerRt s` (K6: `EtcdServer.LeaseRenew.spec`'s inline premise,
  named). `srvHeaderFacts_of_reqM` derives `raftLeaseRead_of_server`'s `srvHeaderFacts` premise.
- **K7**: `bootOk` gains `%Hprt` (the boot's `prt` a `*http.Transport`), an approved strengthening
  of the trusted bootstrap contract. `NewServer.spec`/`specM`/`specG` export `srvPeerRt srv ∗
  srvLessorRd srv E.γ.leases` (at the end of each post).
- **Finding 9** (the Go comment on the header's revision) holds: the leader's HTTP renew handler
  waits for its applied index (`ApplyWaitCommit`). No issue.
- **Gaps, for a later stage**: `srvAuthLeaseLb s E` (a premise of both lease discharges) has no
  source; `NewServer` drops `NewLessor`'s remaining `lessorRdOf` slots (`NewServer.lean`, after
  `NewLessor`'s call), so no run slot supplies the renewal's `lessorRdOf γl` yet.

## The lease rows at the gRPC level (2026-11-01; frozen, merged into `lean`)

Item 6 of the lessor/auth list (`notes/lease-grpc-plan.md`). The unary lease reads of
`v3rpc/lease.go` are translated and proved:
- **`LeaseServer.LeaseTimeToLive`**, **`LeaseServer.LeaseLeases`** (`Spec/.../v3rpc/LeaseServer__*.lean`)
  are over a contract, `raftLeaseRead s E γl S R` (`InvLeaseRead.lean`: the server's two entry points
  at per-call resources `S` and the revision reader `R`). The answers (`leaseTTLOut`,
  `leaseLeasesOut`) are the server's response with its header filled and the key check's verdicts.
  On `ErrLeaseNotFound` the answer is the handler's own response, which carries no verdict and no
  authentication (review finding 2, a margin approved at Freeze). Otherwise it is `togRPCError`'s error.
- **`raftLeaseRead_of_server`** (`ServerLeaseRead.lean`) discharges the contract from the proved
  `EtcdServer.LeaseTimeToLive`/`LeaseLeases` at `S := E.RD ∗ lessorRdOf γl ∗ threadTok`,
  `R := mvcc.storeReader E.s E.γ`, with the two specs' bounds premises. It is linked in `Results.lean`
  as `raftLeaseRead_server`; `leaseTimeToLive_handler` and `leaseLeases_handler` are its results.
- **`errors.Is` twice.** Go calls `errors.Is(err, ErrLeaseNotFound)` twice; a model answering `true`,
  then `false` would reach `fill(resp.Header)` with a nil `resp`. The user's choice was a Perennial
  change, landed as `c4a24e323` (the pin, section "Perennial pin `c4a24e323`" below): `errors.Is`
  returns an answer of Go's walk of the tree over relations for the methods (`IsWalk`),
  deterministic for exact relations (`isWalk_det`). Here `applyErrIs` carries an exact tree
  (`exactRels`; its three leaf constructors in `apply/Base.lean` are the only ones), read by
  `applyErrIs_walk`; `applyErrIs_tree` weakens it for the other callers, and this repository's own
  `errors.Is.spec` is proved by `errors.wp_Is_tree`. The handlers take Perennial's spec
  (`=_root_.Perennial.errors.wp_Is` in the link list) and have no `sorry`.
- **Trusted statement S1**: `leaseTimeToLive`'s contract now gives the response header's ownership,
  and the frozen `EtcdServer.LeaseTimeToLive.spec` passes it on (S2). The user approved both at
  Freeze, with the margin, the exact `applyErrIs` tree and the `leasesRespIs` split. The reachable nil-header panic is recorded in
  `issues/etcd-leasehttp-timetolive-nil-header-panic.md`.
- `etc/gen-init.py`'s v3rpc entry: the dependency indices moved (`Hd37`, `Hd44`) with the new
  `lease` import.

The keep-alive stream (`LeaseKeepAlive`): the section above.

## The lease rows' key checks, Part A: the apply layer (2026-10-31, branch `lease-keys`; frozen at `97c2e6d92d`, the user's approval)

`notes/lease-keys-plan.md` (spec-first; the user's scope: A then B, the lessor's item map, lower
bounds). The auth applier's lease-key checks now state what they check: `checkLeasePutsKeys`/
`checkLeasePuts` give `apply.leaseKeysClass on info I id` (admin, or the write of every key the
lessor's item map `I` attaches to the lease), `checkPutAuth` with the put's lease, the transaction
walk (`checkTxnReqsPermission`, `checkTxnPermission`, `CheckTxnAuth`) the puts' leases'
(`txnLeaseClass`, under a lease view `U`: the read path has none and walks only read-only
transactions). `chainLeaseClass` is a conjunct of `kvPost`/`kvPostF` (not of the auth-on track's
`kvPostFL`), and `apply/Results.lean`'s `chain_put`/`chain_txn` state `reqLeaseClass` beside
`reqClass`. The lessor keeps its keys short (`itemKeysShort`, in `leaseClosers`; `Attach` takes
the key-length premise, which mvcc's put path passes from the request). Every statement proved;
no new axiom or `sorry`; etcd's own tests of the checks pass.

Gaps (recorded in the plan): a revocation's class reaches no chain result (`rqOk` excludes
it); the dispatch (`uberApplier.dispatch`, `Apply`) drops the lease class. Next: Part B, the API layer (`LeaseTimeToLive`, `LeaseLeases`, `LeaseKeepAlive`).

**Part B, the API layer (proved, 2026-10-31).** The user's scope: the checks only
(`checkLeaseRenew`, `checkLeaseTimeToLive`, `checkLeaseLeases`; the entry points stay names-only),
a reader-side model of the lessor (a monotone history of its (lease map, item map) snapshots, lower
bounds), and the restated `NewLessor`/`Recover` axioms (text unchanged, definitions grown; the
user's approval with an axiom review, `axiom/lessor-reader`, `881a927f93`: survives). Frozen at
`211662f7ba`; every statement proved since (the plan's "Prove"): the lessor's proofs carry the
history (`LessorHist.lean`, `hist_append`), the three checks are linked in the server's
`Link.lean`. A passed check says, of the request's principal: auth off, or admin, or the
permission of every key of the lease at a lessor index no older than the caller's lower bound,
each at an auth state no older than its own. No new axiom or `sorry`. Found:
`issues/etcd-lease-timetolive-keys-toctou.md` (LeaseTimeToLive returns keys it did not check).
Perennial: a typed points-to's fraction validity (`notes/perennial-changes.md`). Next: the entry
points (`LeaseRenew`, `LeaseTimeToLive`, `LeaseLeases`), which would give the checks their lower
bounds.


## Watches across a compaction (W1–W3, D7/D8 merged into `lean` 2026-11-01; W4 on `watch-w4`)

`notes/watch-compaction-plan.md`. The user lifted M2's F1 (no watchers in compaction mode), kept
the client's `watcher.Watch.spec` (a compaction response is an error), chose to extend
`compactkv`, and approved the token's fact `mvcc.watchNoDup γ := noCompactor γ ∨ noDupKeys γ`
(refining the Draft's mode gate; `decisions.md`). Done:
- **W1, mvcc**: compacted watchers in the state model (live by their open channel; behind a
  compaction revision, `crevLb`); `chooseAll`/`choose` send the compaction response; `rangeEvents`
  from the compaction revision; `cancelWatcher`'s compacted branch; `syncWatchers` over the store's
  compaction revision (`SyncCompactLemmas.lean`: the state after `choose`, the behind members
  skipped).
- **W2, v3rpc**: `mvccResp` carries the compaction revision, canceled if set (D6); `sendLoop`.
- **W3, client**: the substream's channel carries compaction responses (`respKindOk`), `run`
  dispatches one as an error (`reg_pre_cmp`), `serveSubstream` delivers it and stops.
- **D7/D8**: v3rpc's create token and the client's member facts carry `watchNoDup`; every server
  so far gives its no-compactor arm (`isWatchServer_watchNoDup_env`).
- **W4** (branch `watch-w4`): `compactkv` watches the last round's key from revision 2 after the
  rounds; its member's store gives `noDupKeys` from the rounds' invariant (each revision one put,
  `oneValW`), `etcd_compactwatch_safe` unchanged.

## M2, the apply side (branch `m2-apply`, merged into `lean` 2026-10-31)

**Done (2026-11-01).** Compaction is in the server's model: the request path (`EtcdServer.Compact`),
the apply side (the backend's `Compaction`, the chain's triple, `dispatch`/`Apply`, `applyEntryNormal`'s
compaction arm), the storage side and `NewServer` in both compaction modes are proved; the client's
`kv.Compact` is proved; `examples/etcd/compactwatch`'s closed theorem `etcd_compactwatch_safe` is proved and `putgetc`
rests on the same proofs (both still on the server's snapshot-track `sorry`s). The entries below are its history.

What is left, none of it M2's goal: restore in compaction mode (the interim restriction "a snapshot
installed only with the mode off", `specSnap`'s `d.cm = false`; of the storage plan's "B2 by sealed
logs", the mvcc half is switched (2026-11-01, `notes/decisions.md`, "M2's B2, the mvcc half
switched"), the snapshot half is its unswitched design); `kvApplied`'s `crevOf` clause (deferred, `notes/decisions.md`,
"stage 4c"); the compaction arm with auth on (`applyEntryNormal` applies compactions on the auth-off
path only), with the auth-mode merge of `applyAll`/`run`'s `spec`/`specOn` (the apply plan's stage 5,
which needs nothing of M2 and waits on SNAPSHOT-SORRY #7/#8); one token count in place of `bootstrap`'s
`N + N` (the user's later, moved to restore in compaction mode: `notes/decisions.md`, "One token count goes with restore in compaction mode"); the Draft modules (`M2ApplyDraft*`, `M2StorageDraft*`, `M2ApplyProbe` under
`etcdserver/`, `apply/` and `mvcc/`; they import only each other) to delete or fold in.

**The client's `kv.Compact` (2026-11-01, branch `m2-kvcompact`; the user's approved candidate 3,
`.claude/skills/spec/examples/compact-client.md`)**: `kv.Compact.spec` (a reached revision `kvRevLb`,
past `0`, compaction mode, no options; no update: a compaction is not a client-visible state
change) proved over the new translation (`OpCompact`, `CompactOp.toRequest`, the retry client's and
the stub's `Compact`). `kvRevLb γk r`: the cluster's requested raft log reaches revision `r`
(`KVNames.rlog`, `kvSame`), in place of `cmpReach`; `kv.Put.spec`'s post gives it. The server side:
`EtcdServer.Compact.spec` takes `kvRevLb` (weaker), every server registers `Compact` (the handler
glue `etcd_compactHandlerOk`; `NewKVServer` exports the admin guard). **`examples/etcd/compactwatch` verified (2026-11-01, branch
`compactkv-proof`)**: the closed theorem `etcd_compactwatch_safe` (`Results.lean`; collection
`etc/tcb-collections/compactkv.txt`): five rounds, round `i` puts `k_i ↦ v` (distinct keys, the
user's choice), compacts at the revision before the put's (`client_Compact_kv`, the `kvRevLb` the
put's reply gives) and gets `k_i`, panicking unless it reads `v`. The rounds' invariant
(`compactkv/Rounds.lean`: a monotone count of the rounds whose put fired, putgetc's monotone route
over a list of keys); `common.alloc1` exports the KV names' mode. Decisions: `notes/decisions.md`,
"The client's `kv.Compact`". **Step 3, a get at an old revision (2026-11-01, branch
`compactkv-oldrev`)**: from the second round, `Main` also gets the previous round's key at that
round's put's revision (the revision the round compacts at; `clientv3.WithRev`) and panics if the
get succeeds with another value; an error (`ErrCompacted` once a compaction passed the revision)
skips the check. In a run every such get succeeds (checked by hand with the error made a panic). The
wrapper `client_Get_kv` (`kv.Get.spec` with `WithRev`: the key's key-values of the store at the
revision read; `srvRangeOk_getKeyRev`); the rounds' invariant keeps, besides the count, the list of
the rounds' first firings' revisions (a mono list at `γl`; a put's update may fire more than once,
so the reply's revision is a firing's, at or after the first) and the history fact that round `j`'s
key holds `v` from `L[j]` on (`roundsOk`, a commit keeps earlier revisions: `KVState.commit_at`);
`getAtAu_round`. No new axiom.

**`examples/etcd/compactwatch` (2026-10-31, branch `compactkv`; Go only, steps 1-2 of the user's)**: putgetc
under compaction pressure, since putgetc's run compacts nothing (the revision compactor polls every
5 minutes). Five rounds of a `Put`, a client `Compact` at the revision before it (its error ignored:
the auto-compactor may be ahead) and a `Get` that must return the round's value. Its test checks the
compactions happened (reads at old revisions fail with `ErrCompacted`, the last compaction's revision
still reads). Not translated (no `etc/goose.py` project yet) nor specified. Next, spec-first: the
client's `kv.Compact` spec and the contract from the `Put` response's revision to
`EtcdServer.Compact.spec`'s `srvRevLb` (G2's gap again), then optionally a `Get` at an old revision
(the old value or `ErrCompacted`). Aside: `putget3`'s test fails ("failed to create WAL") when run in
one `go test` with other examples, also without `compactkv`; alone it passes.

**Item 14 (2026-10-31, branch `m2-specd`)**: `NewServer.spec` is the merged statement (the mode the
configuration's: `E₀.cmp = decide (retention ≠ 0)`; `bootstrap` at `N + if E₀.cmp then N else 0`);
`specCompact`/`wp_proofCompact` gone, `wp_NewServer` (generated) covers both modes, putgetc uses it.
Later (the user's): one token count in place of `N + N`, with restore in compaction mode (`notes/decisions.md`,
"One token count goes with restore in compaction mode"); the examples' `Hwb` premise dropped (derived from `Hn`).

**`NewServer.specCompact` proved (2026-10-31, branch `m2-newsc`)**: `NewServer.wp_proofG on cmp`
(`NewServer.specG`) is `NewServer`'s proof in both auth modes and both compaction modes; `wp_proofM`
and `wp_proofCompact` its instances, `wp_proofCompact`'s `sorry` gone. In compaction mode: the store
at the compacting instance (`server_kv_watchable_ofM`), `v3compactor.New` (revision mode), the post's
closer without the right (`srvKVCloserW`), the apply thread's right and write-back stock
(`CmpSupply.lean`: `srvCmpStock` from `N` more of `bootstrap`'s tokens, so the compaction chain takes
`bootstrap`'s contract at `N + N`), and the compactor's run contract built in `start` from its views
(`compactorRun`'s wand; `revGetterOk_server`). putgetc rests on it (linked by hand in `MainLinked`).
Next: item 14 (`NewServer.specD`, read off `specG`), restore in compaction mode, stage 5.

**`srvEnvOkD` in place, the compaction arm (2026-10-31, branch `m2-envok`, the user's (a))**: the
store's backend at the server's mode (`srvEnvOk`'s `d.cm = E.cmp`); a snapshot installed only with
the mode off (interim, `specSnap`'s `d.cm = false`); `applyEntryNormal` (auth off) applies a
compaction entry (`ApplyCmpArm.lean`: `plainOrCmp`, `kv_entry_claim`, the NOSPACE check by the
compaction's named error); the compaction a `storeKind`, its answer `ErrCompacted`/`ErrCorrupt`. Left:
restore in compaction mode, `kvApplied`'s `crevOf` clause, stage 5.

**Merged into `lean`** (2026-10-31, after lean's request-size, depth and key-length work: their premises
and the mode's ties combined in `srvReqFieldsAt(M)`, `kv_prop_au(_M)`, the boot allocations with auth
on, `CompactMode.lean`'s `irrDepthOk_of_compactPropOk` over the scoped `compactPropOk`). Gates: build,
trust base (769 axioms, 16 `sorry`s), translations, initializers pass; 9 collections updated (the
servers now reach `store.Compact`'s callees through the backend's `Compaction`: existing axioms,
newly reached); the `lintest-logkvcompact`/`-logkvsnap` link headers and `issues/INDEX-reviewed`
fail on `lean` as before.

**Draft** (2026-10-30, `0a88a357f8`; plan and statements: `notes/m2-apply-plan.md`). Three Draft
modules, imported by nothing (no `axiom`, no `sorry`, nothing switched):
`etcdserver/apply/M2ApplyDraft.lean` (the apply package's compaction arm: `dispatchOkD`,
`cmpOwn`, the chain's `Compaction` triple, `applierV3backend.Compaction.specD`,
`uberApplier.dispatch.specD`/`Apply.specD`; glue `cmp_store_pre`, the backend's `Compaction` meeting
`store.Compact.spec`'s precondition), `etcdserver/M2ApplyDraft.lean` (the one KV invariant `kvInvD`
in the cluster's mode, `kvInvD_off` today's at `cmp = false`; `reqPropOkD`; the compaction revision
of the committed log `crevOf`, monotone, `-1` or `≥ 1`, its apply step `crevOf_step`),
`etcdserver/M2ApplyDraftSpecs.lean` (`NewServer.specD`: `spec` merged with `specCompact`;
`EtcdServer.Compact.specD` over the general `isServerReq`). Agent's decisions A1-A7 (the revision a
field of `ApplyKV`, the right in the apply state, `NoDelPutAt` from the admitted writes until the
fork fix, ...); gaps G1-G5; `applyAll`/`run`: `run` unchanged, `applyAll`/`applyEntries`/
`applyEntryNormal` one pure conjunct each; the 3-member `putgetc` scoped. For the user: Q1-Q5 (one
batch). Next: review round 1 (`spec-reviewer`) on the Drafts. Checked: full `lake build` of the base
(11247 jobs), `lean-check -a` and a targeted build (3816 jobs) of the Drafts.
**Checkpoint (2026-10-30, for a session handoff):** the user's Q1-Q4 recorded; review round 1 done
(`notes/spec-first-study/m2-apply-review-1.md`: F-1..F-6). Resume at `notes/m2-apply-plan.md`,
"Resume here" (next: the round-1 repair).
**Round-1 repair (2026-10-30):** F-1..F-6 repaired in the Drafts (`m2-apply-plan.md`, "Review round 1:
the repair"): `store.Compact`/`updateCompactRev` drafted without the unreachable `ErrFutureRev` arm
(`cmp_not_future`: the store's log authority extends the caller's certificate), the compaction's
error arm with no trace, `isServerReqD` (the KV invariant in the server's mode), `compactPropOkD` in
the entry's claim, every item in the fork fix's form (no `NoDelPutAt`: dropping it from mvcc's specs
now gates the switch), `srvKVCloserW` and `srvKVCloserM_split`; `dispatchOkM` in place of redefining
`dispatchOk`; `Apply.specRecD`. Four new items (18-21).
**Round-2 repair (2026-10-30):** N-1 (the shapes by the mode: `rqShapeD cmp`, `kvWorkD`, `entryOkMD`,
today's off by `rfl`) and N-2 (`srvReqFieldsAtD`, the switch's text, in place of a second invariant
copy), both caused by round 1's repairs (`notes/spec-first-study/m2-apply-review-2.md`). Review round 3 (`m2-apply-review-3.md`): two
more first-tier findings of the same kind (R3-1, R3-2: other carriers of the off `logShape`/`kvInv`);
the user's Q6: (a), the switch stated in place (`dispatchOk`, `kvInv` redefined, carriers'
texts kept; the ties `srvReqFieldsAtD`/`srvKVInvsD`; off laws `kvInvD_off` ⊣⊢,
`logShapeD_plain`); Drafts restated and built; consolidated item list in `m2-apply-plan.md`,
"The switch in place". Review round 4: one first-tier finding (R4-1, the mode tie needs
`ρ.rd.kv.cmp = E₀.cmp` in the interim `NewServer` texts: item 14'), repaired in the list. Round 5: F5-1 (the
commit step needs `kvCertInv` in the request path's view) and F5-2 (`Compact.specD` at `ρ.rd`),
repaired; items 8/12/13 unchanged in text (the claim derived in `applyEntryNormal`'s proof). Round 6: R6-1 (the tie in
the auth-on arm had no producer), repaired by `kvTieM` (`True` on). Round 7: nothing in the first tier; the
review rounds end (first-tier findings per round 6, 2, 2, 1, 2, 1, 0). Next: the user's approval
batch (Q5, the consolidated items of `m2-apply-plan.md`'s "The switch in place"; Q3 open).
**Approved (2026-10-31):** the user approved the batch (Q5: items 1-15, 17-21, 14'). **The Probe,
item 18 (done, 2026-10-31):** mvcc's `store.Compact`, `compactLockfree` and `updateCompactRev` without
the `ErrFutureRev` arm (`78024e8cd9`: the branch is contradictory in `updateCompactRev`'s proof, the
store's log authority extending the caller's certificate) and without `NoDelPutAt` (the model's
`kiGet_avail` re-proved over the fixed loop's `genRecreatedAt`; `named_not_del`,
`rangeAnswers_not_del`, `delKey`, `compactJobPre` without it, `crevSafe` only the certificate);
`mvcc_store_Compact` proved of the new statement, the Draft's `specD`s `rfl`-equal and retired.
Not changed: `CompactMode.lean`'s interim `irrNoDelPut` (the switch replaces that family), v3rpc's
`check_gives_nodup` (its `noFromKeyDelL` no longer needed by compaction; a separate cleanup).
`NoDelPutAt` itself is kept (`M2StorageDraftRestore`'s Draft names it). **G2 (done, 2026-10-31):** Q3's (a) as an invariant
law is not available (`certOk` of the committed log lives only under `revMu`); the user approved the
variant (a'): `store.Rev.spec` returns `certOk` of the log it read (as `store.Read`), `srvRevLb` carries
it, and `cmpReach_of_srvRevLb` (server Draft, proved) turns it into the compaction's KV certificate.
**The commit step's compaction arm (done, 2026-10-31):**
`kv_prop_au_cmp` (`etcdserver/M2ApplyProbe.lean`, imported by nothing, no `axiom`/`sorry`): a
compaction proposal's update over `kvInvD`, its claim from `cmpReach` through `kvCertInv`
(`cmpReach_reqLb`, before the update) and `srvReqLogLb_prefix` (inside it); today's three arms over
`kvInvD` and the auth-on twin are left for the switch (mechanical). **S3-3's transfer lemma (done,
2026-10-31):** `kv_entry_claim` (`M2ApplyProbe.lean`): an entry of the committed log gets its
compaction claim from the KV invariant's (`cmpEntryOk_transfer`: `srv_eqv_prefix`, `kvModel_eqv` at
the prefix before it), with the hypotheses `applyEntryNormal`'s proof already passes to
`kv_log_plain`. **G1 (done, 2026-10-31):** only the shapes remained (S3-3 dropped item 8's
`cmpLogOk` clause): `clusterWorkloadOk_ofD`, `clusterWorkloadOk_of`'s proof over `kvInvD` and
`logShapeD`. **The Probe is done**, no surprise; next the switch (its remaining work:
`m2-apply-plan.md`, the end of "The Probe"). **The switch (started 2026-10-31, the user offline: "keep
going"):** five stages (`m2-apply-plan.md`, "The switch"). Stage 1 done: `applierV3backend.Compaction`
specified, proved and linked (vocabulary in `apply/CompactArm.lean`); three repairs to the approved
draft, the agent's (`notes/decisions.md`, "M2 apply side, the switch's stage 1"): `watchableStore.Compact`
added to the mvcc Goose configuration (translation regenerated), `mvcc.readView.Range.spec`
strengthened with `todo` (no `nil` result at a never-done context), `cmpRespOk` without the
header's revision. Stage 2 done: `applierTriples` gains the chain's `Compaction` triple (`cmpTriple`), proved by the five chain constructions. Stage 3 done (the user chose (b)): `dispatchOk` admits a compaction, the answers carry its case and the trace, A1 (`ApplyKV.crev`, `applyKV`'s `cmpOwn`, `applyStep`'s crev clause), the uber's `dispatch`/`Apply` specs and `Apply.specRec` with `cmpAdmit`, `dispatch`'s compaction arm proved; the snapshot track's `snap_applyKV` takes the received backend's `d'.cm = false` (state at `-1`). Full build green, tcb unchanged. Stage 4 in part (2026-10-31: 4a `6453326ef2`, 4b `f37812d9da`, 4c (1) `689aac745d`): `KVNames.cmp` and the
ties; `kvInv` in place over `plainLogM γk.cmp` with the compactions' claims; `reqPropOk` with the
compaction form and the commit step's compaction arm. The tie in `srvKVInvs` carries S-5's law
`kbCmpM E.γ.kb ↔ E.cmp`, so the apply thread (D22's `srvEnvOk`: `d.cm = false`) derives the mode off:
`applyEntryNormal`'s compaction arm waits on the snapshot track's `srvEnvOkD` (since done, `m2-envok`).
4c (2): `EtcdServer.Compact` over the general request-path spec (`specCompact`'s `sorry` retired:
19 `sorry`s), `CompactMode.lean`'s family retired. Left, waiting on `srvEnvOkD`: the compaction arm
and `kvApplied`'s `crevOf` clause (deferred, `notes/decisions.md`, "stage 4c"); stage 5 blocked (Q4).
## A depth premise for `proto.MarshalIRR` (2026-10-31, branch `irr-depth`)

The repair of `proto.MarshalIRR.wp_proof`, false of a request deeper than protobuf-go's recursion
limit (`axiom/txn-nested-wire`'s attack 9, `issues/etcd-txn-nested-depth-apply-panic.md`): the
user's approved design (`notes/decisions.md`, "A depth premise for `proto.MarshalIRR`"), built as
drafted, every statement proved; no new axiom or `sorry` (the axiom keeps its name, restated).

- The axiom takes `apply.irrDepthOk rq` (`apply/IrrDepth.lean`: the transaction at most 9999
  messages deep), its post unchanged; the axiom review of the restatement survives
  (`notes/axiom-review/marshalirr-depth.md`; Go checks of the depth accounting at the boundary).
- The server's proposer (`processInternalRaftRequestOnce`, `raftRequest`) and a writing
  `EtcdServer.Txn` take the depth premise; `txn_applied` takes `hd`.
- v3rpc discharges it: `v3rpc.txnCheck_msgDepth` (a checked transaction at budget `n` is at most
  `2n + 1` deep), the `*kvServer` keeps `maxTxnOpsOk (sint.Z n)` (`n ≤ 4999`), `kvTxnOk` is over the
  model's depth.
- **Scope restriction**: `NewServer.spec`/`specCompact`/`specM` take `v3rpc.maxTxnOpsOk (sint.Z
  cfg.MaxTxnOps')` (etcd accepts any budget; the default 128 meets it; the examples discharge it).

Details: `notes/irr-depth.md`.

## Nested transactions in the client: proved (2026-10-31, branch `txn-nested`)

The approved design (`notes/txn-nested.md`; the user's decisions there) is frozen and proved:
`Then`/`Else` take operation trees (`opsTAt`, `OpT.txnOps`), `Op.toRequestOp`/`isWrite` take a tree,
the new `Op.toTxnRequest.spec` is linked; the trusted wire model of `*pb.TxnRequest` sends nested
requests (`reqOpAt`'s nested case, structural `reqOpsAt`) and the decoded copy's delete facts reach
every depth (`txnWireOk` over `delWiresAtT`); with auth on, `etcdTxnSpecOn`/`txnUpdAtOn`/
`client_txn_on` admit writing transactions with nested ones under `txnNestOk`. The auth-off `Commit`
stays plain-only, a recorded scope restriction (`notes/decisions.md`, "Nested transactions with auth
on only"). The ten plain `Then`/`Else` calls use the corollaries `v3.txn.wp_Then_plain`/
`wp_Else_plain` (`client/v3/TxnPlain.lean`). The wire model's axiom review (grpc `Invoke`'s send side)
was resolved by invoke-size's encoded-size premise, folded in at the merge (`a095a3b5e5`); the
freeze (`3c15ab5252`, `notes/txn-nested.md`, "The freeze") and the proofs ("Proved" there): no
`txn-nested` stub left, no new axiom, the trust baseline back to `lean`'s `sorry`s.

## The encoded-size bound at grpc's send side (2026-10-30, branch `invoke-size`; partial)

The repair of `Invoke`'s and `NewStream`'s refuted axioms (`notes/decisions.md`, "The encoded-size
bound at grpc's send side").

- **Done:** the gRPC layer, the wire models, the client's specs and results, cache/v3's client
  contracts with their adapters, and the cache (`New` takes `pfx.length ≤ 2 ^ 28`). These
  build.
- **Left:** concurrency (with STM), leasing, recipes, k8s, the examples and the checks. The build
  is red from these on.
- **v3lock and v3election:** decided, (a): the receive-size fact (`v3rpc.grpcRecvBytesOk`,
  `v3rpc/RecvLimit.lean`; `notes/decisions.md`, "The receive-size fact") is a premise of their
  specs, with the configuration premise `etcdMaxRequestBytesOk` (true at the 1.5 MiB default). It
  is not yet used: their proofs need `concurrency`'s bounds first.
- **Server side:** repaired (2026-10-31, branch `reply-size`) under the named workload premise
  `grpcRepliesFit`, a premise of `grpc.start` carried by the server tokens; false of etcd under a
  client sending nested keys-only transactions (`issues/etcd-txn-keysonly-reply-alloc-panic.md`).
  `notes/reply-size.md`. The axiom review survives (`notes/axiom-review/grpc-start-replies.md`).
  Its four docstring corrections are applied (docstrings only).
  Its retirement (#81, the FIT route, `grpcRepliesBounded` per service: KV, Lease, Watch) is narrowed for Watch
  (coordinator-E #81 7462907276, F1 option (E)): the Watch reply bound retires `grpcRepliesFit` first only for the
  workloads whose bound fits (k8s, the cache-only dist table, the other dist workloads, putget); the auth-off dist
  table with the kv/txnlin/partition workloads keeps `grpcRepliesFit` until option (B) (a KV-invariant clause bounding
  a committed entry's put values by `MaxRequestBytes`, plus a prevKV amortization lemma), since
  `1000 · writesMax (3) · eventRecMax` at `valMax = MaxRequestBytes` is 9.44 GB > 2^32 (`grpc/s14w/WATCH-PLAN.md`
  §2.3). The control responses' part is done: `v3rpc.ctrlP` bounds their cancel reason by `EtcdPb.cancelReasonMax`
  (127; step W6, 2026-12-06, `WatchReasons.lean`).

Details, the departures from the draft and what `txn-nested` must fold: `notes/invoke-size.md`.

## The key-length law (2026-10-31, branch `invoke-size`)

`EtcdModel.etcdState_keys`: every key of etcd's state is at most `etcdKeyMax = 2 ^ 27` bytes, from
etcd's `MaxRequestBytes` check (`NewServer` takes `v3rpc.etcdMaxRequestBytesOk`) and one trusted
conjunct of `proto.MarshalIRR`'s post (commit `0d43bc2dd8`, for an axiom review before landing).
`notes/keylen.md`; `notes/decisions.md`, "The key-length law".

- **Done:** the server (the KV invariant, the read view's floor, `readM_keys`), the client's
  instances and reply predicates, and its users: recipes' `Queue`/`PriorityQueue.Dequeue`,
  `RWMutex.waitOnLastRev`, `DoubleBarrier.Leave`; concurrency's `waitDelete` (premise
  `key.length ≤ 2 ^ 30`), `waitDeletes` (premise `pfx.length ≤ 2 ^ 27`, its own get),
  `Election.observe`'s watch.
- **Leasing:** `revokeLeaseKvs` and `revokeFallback` (internal) take the bound of the keys they
  revoke, which `revokeRange` and `serverTxn` prove from their responses; leasing builds.
- **Pass 4, the examples** (`notes/invoke-size.md`, "Pass 4"): done but for k8setcd3's `call`
  (the Update branch: `GuaranteedUpdate`'s premise on a no-op update). No closed theorem's
  statement changes; linkvtxn's and k8setcd3's `GenIn` bound their inputs' strings.
- **Concurrency** (2026-10-31, `d7df00b610`): done. The held key is bounded by Perennial's
  `SprintfOut.str_x_named_int64` (`pfx.length + 17`), kept in `mutexState`/`electionState`
  (`2 ^ 28`); `ResumeElection` takes the bound on its `leaderKey`; the transactions' sizes are exact
  (`acquireTxn_size`, ...). Every `concurrency` module and v3lock's and v3election's build.
- **The value-length law** (2026-10-31, the user's choice; `notes/vallen.md`): every value of
  etcd's state is at most `etcdKeyMax` (`EtcdModel.etcdState_vals`, three instances), threaded as
  the keys (the `*KeysLe` predicates now bound keys and values, renamed `*PutsLe`). The trusted
  change is commit `f5c9aceb9a` (`proto.MarshalIRR`'s `irrPutsLe`; its axiom review to be redone).
  `store.GuaranteedUpdate.spec`'s premise is Go's write condition (stale or the encoding differs),
  with the read value bounded; k8setcd3's no-op update closes from it. Pass 4 is done: the full
  build is green.

## C1's A4 and A5: the served `Authenticate` with auth on (2026-10-31, branch `auth-a4`)

`EtcdServer.Authenticate` specified and proved in the mode `on γa`
(`Spec/.../etcdserver/EtcdServer__Authenticate.lean`; linked in the server's `Results.lean`,
`server_authenticate_on`, over `server_raft_request_on`): the read index, the revision loop of
`CheckPassword`, `GenTokenPrefix` and one proposal (`AuthnOn.lean`: `irrAuthenticate`, admitted by
`reqPropOkOn`, its answer `appliedOkM_authn`), the `defer` clearing the password; the auth store's
side is `authnStoreOk` (`AuthnStore.lean`), of its invariant (`authnStoreOk_of_authInv`), exported
by the start chain (`authStoreKit`, `NewServer.specM`'s and `memberUpOn`'s `srvAuthStoreOn`). The
gRPC side (A5): `_Auth_Authenticate_Handler` translated and proved, `Authenticate` in
`v3rpc.authRegs`, the handler `etcd_authenticateHandlerOk` and the stub `etcd_kv_auth_served_onA` proved
(`client/v3/AuthnServedOn.lean`; it replaces the old `etcd_kv_auth_served_on`, taking its name), its new
premise `authnStoreOk` from `memberUpOn`. Trust base: `tokenSimple.genTokenPrefix`'s axiom
strengthened (no error, a prefix with no space; decisions.md, "C1's A4 and A5"); the `sorry` of the
served `Authenticate` gone. authkv's `Main` now rests on `startServer` (pending), `Work`'s T4 (proved 2026-10-31) and the
server's apply/raft-node `sorry`s.

## Perennial pin `d62b13ac1` (2026-10-31, branch `pin-d62b`)

The pin `6da88b280` -> `d62b13ac1` (Perennial `lean`, 3 commits): `fmt.Sprintf`'s model formats
`%x` of an integer (`21b7311b5`: `SprintfOut.hex`, `fmt.hexadecimal`), and formats a value of a
named integer type without formatting methods as its underlying integer (`a4e2fb9e6`, `d62b13ac1`:
a GooseLang instruction `TypeAssertUnderlying2`, at integer underlying types only;
`fmt.IntArgValue.named`, `fmt.NoFmtMethods`, `fmt.IsIntArgType`, which `fmt.ArgWf` now admits).
For concurrency's `Sprintf("%s%x", pfx, s.Lease())` with a `LeaseID`, Perennial has
`SprintfOut.str_x_named_int64` (`out = pfx ++ hexadecimal n`, at most 17 bytes more).

- **Translations.** `etc/goose.py --check --perennial` with the new translator: no file changed
  in any project. `etc/gen-init.py --check`: 199 files up to date.
- **What broke**: the fmt API's new instance arguments, three files. `ArgsWf`, `ArgWf`,
  `SprintfOut`, `IntArgValue` and `SimpleDirective` take `[GoSemanticsFunctions]`, which a pure
  section without `HeapGS` does not get from `go.Semantics`; `ArgsWf.cons_string`/`cons_int` take
  `[go.string ↓u go.string]`, and `cons_other` takes `¬ IsIntArgType t`. Repairs:
  `traceutil.fieldsWf` and its seven lemmas (`traceutil/Defs.lean`) take `[GoSemanticsFunctions]`
  (and `[go.string ↓u go.string]` for `cons_string`/`cons_int`, `[go.bool ↓u go.bool]` for
  `cons_bool`, whose `¬ IsIntArgType go.bool` case rewrites by `go.is_underlying`); k8s's
  `argWf_string` (`storage/PrepareKey.lean`) takes the same two and uses
  `fmt.not_isIntArgType_string`; `recipes/InvRecipesSeq.lean`'s `sprintf` section has
  `[GoSemanticsFunctions]`. Only instance arguments were added (at every use they are
  `go.Semantics`'s); no statement changed.
- **The `SprintfNamed` axiom** (`Proof/fmt/SprintfNamed.lean`, `LeaseID` arguments) stays true:
  its conclusion `SprintfOut format xs s` now determines `%x`/`%d`/`%v` of a `LeaseID` (as Go
  formats it) where it was arbitrary. Its docstrings are updated. It is now redundant in principle:
  `fmt.wp_Sprintf` admits `LeaseID` once `fmt.NoFmtMethods LeaseID.ty` is proved
  (`NoFmtMethods.of_methodSetIs_nil`, from a `go.MethodSetIs LeaseID.ty []` fact, which the
  generated proof of `client/v3` does not state today), so
  `Mutex.tryAcquire` and `Election.Campaign` could drop it (a follow-up, not done here).
- **Checks.** Full `lake build` green. `etc/tcb-report.py --check` and every collection
  match (766 axioms, 20 `sorry`s: no change; no `--update`). `etc/api-check.py` and `etc/gen-interface.py
  --check --layout` on `etc/api/raft.txt` pass (no interface change). `etc/gen-link.py`: every
  mode matches its `Link.lean` but `--lintest-logkvcompact` and `--lintest-logkvsnap` (a docstring
  wording, predating the bump; the four `raftAsm` differences of the last bump are gone);
  `etc/gen-btree-link.py` matches.
- **Tooling.** `etc/lean-check.py` with `LAKE_OPTS=--packages=...` is still unsafe (section
  "Perennial pin `6da88b280`", "Tooling note"): this time its server's `lake setup-file` did check
  out the worktree's pin in the shared `.lake/packages/perennial` (and another session's moved it
  back minutes later). Use `lake build --packages=...` on the modules.

## Kubernetes' etcd3 store, phase 7 planned: `TestCorrectness` itself; `GetList` translated (2026-10-31, branch `worktree-k8s-etcd3-correctness`)

The next target for the etcd3 store is the `etcd3` case of Kubernetes' storage correctness test
(`TestCorrectness`, the storage layer's robustness test: 8 concurrent clients, watches, porcupine,
the replay, the watch validator). `k8setcd3_safe` covers a restricted subset of its traffic:
Create, Delete and GuaranteedUpdate without preconditions or cached objects, consistent Gets, no
lists or watches. The gap and the stages that close it (7a-7g) are in `notes/k8s-etcd3-plan.md`,
"Phase 7". Among the findings: for stale reads, `correctness.Model` checks only the resource
version and leaves contents to `Replay.Validate` along porcupine's linearization, so the verified
porcupine has to return its linearization.

- **7g done** (2026-11-19, the user's Freeze): `Main*` run the maintainers' checker (`Model`, `Replay`,
  `WatchValidator`) on every failure-free history, proved; closed statements unchanged; +10 axioms
  (`notes/k8s-7g-trust.md` §12). Follow-up: (B') `ListAccessor` (`notes/k8s-7g-listaccessor-bprime.md`).
- **7a done**: `store.GetList` translated (gap G2 closed by Perennial `caa9d07ee`, already in the
  pin): `!store.GetList` dropped from `etcd3.toml`, 476 lines of `Code`, elaborates; the full build passes
  (11245 jobs), `etc/goose.py --check` and `etc/tcb-report.py --check` (766 axioms, 20 `sorry`s) unchanged.
- Next: 7b, the precondition, cached-object and `ignoreNotFound` paths of `Delete`/
  `GuaranteedUpdate`/`Get` (nothing new from etcd).
- (2026-11-01) The store's specs redesigned with the `spec` skill, three candidates and two
  `spec-reviewer` rounds (scratch files, not committed; waiting on the user's decisions): one KV
  in place of the member lists, the updates in the triples, the general methods (preconditions as
  data with the model's own error, a cached object held by the key at its revision, Get's minimum),
  errors through laws. Found: the store trusts a cached object at the current resource version
  (`nonissues/k8s-etcd3-cached-object-trusted-at-current-rv.md`).
- (2026-11-02) Prophecies added in Lean only, proved sound: Perennial branch `proph-erasure`
  (`withProph`, `goose_adequacy_withProph`, the example `prophkv`); `notes/perennial-changes.md`,
  "Prophecies in Lean only". (2026-11-03) Per-call too: `goose_adequacy_funcProph` (one function
  run under a prophecy of its result, in a patched Go model whose `go.Semantics` `patchSem`
  proves), so `prophkv`'s `GetAny` has a plain logically atomic spec; the closed theorem takes
  premises that the model returns no out-of-call reference to the function (`ModelOk`). Not
  landed in Perennial, and deferred: for now a prophecy is a checked patch of the Go code
  (`etc/proph-patches/`, `etc/proph_patch.py`; `notes/decisions.md`, "Prophecies as patches of the
  Go code"); the in-Lean approach is dropped (branch kept, unused). The fork's prophecy is now a patch (etcd pin
  `673da07c8`), and `examples/goose/prophkv` proves `GetAny`'s plain logically atomic spec over a
  prophecy patch, `goose_prophkv_safe` with the standard axioms only.

## M2, the storage side (2026-10-30, branch `m2-storage`)

**Merged with G2's freeze** (`lean` `51b0f7adad`): v3rpc's `upOk γ M Up`/`watchUp R` create arm is `mvcc.watchTok ∗ □ auth.authPubLbM … c.bound ∗ mvcc.noCompactor ….st` (G2's bound, then step 1's conjunct; text in `notes/m2-storage-plan.md`, "Merge of lean at 51b0f7adad"); `recvLoop` and `watchGRPCStream.run` repaired for it.

`notes/m2-storage-plan.md`. The M2 work below the apply loop (the auth-mode merge has not landed for
the apply loop, so nothing above the store's construction is touched). Draft, checked, nothing
exported or trusted switched:
- **Draft** (`mvcc/M2StorageDraft.lean`, `etcdserver/M2StorageDraft.lean`, and since review round 1
  `api/v3rpc/M2StorageDraft.lean`, `client/v3/M2StorageDraft.lean`; imported by nothing):
  `New.spec`/`newWatchableStore.spec` in compaction mode give the compaction right's half
  (`crevRightM γ.st`) beside the closer instead of freezing (P3); `isWatchableStore`'s frozen fact
  gated by the mode (`wsFrozenM`); no watchers in compaction mode as a client-side premise (review
  round 1's F1, the user's): the create token (`storeWatchParams`'s `T`, v3rpc's `upOk`/`watchUp`)
  carries `crevFrozen`, the watch clients' member facts hold it, `NewServer.spec`'s off post gains
  it; the watch-store invariant's `wsWatchFrozen`. The glue proved: `compactRight_of_wsCloser`,
  `server_kv_watchable_ofD` (one lemma over `d`, either mode), `kbWTSupplyM_of_srvWTPool` (R2-7).
- **F2 drafted against D22's predicates** (review round 1, the user's: the backend's name frozen in
  compaction mode; **for the collaborator**, nothing of D22 changed): `srvBeOwnD`, the apply
  thread's quarter of `E.γbe` discarded when compacting (`srvBeFrac`), giving the compaction's
  supply (`kbWTSupplyM_of_srvBeOwnD`). D22 statements that would change: `srvBeOwn`,
  `srvBeOwn_frag`, `srv_be_swap` (gains `¬ kbCmpM E.γ.kb`), `SnapApplyKV`'s rebuild at the new
  backend, `NewServer`'s allocation (`srvBe_allocD`); `notes/m2-storage-plan.md`, "After review
  round 1".
- **Not every statement reads as today at `cm = false`** (review round 1's S4): the create token
  and the watch clients' facts gain `crevFrozen` in every mode, and `NewServer.spec`'s post gains it.
- **Switched, internal** (every statement reads as before at `cm = false`): `mvcc.writerOwn` counts
  `retiredAt γ (2 + nJobRd γ.kb)` (`writerOwn_off`); `bootBackend_of_newPost` keeps `fkV` (and
  `srSlot`), `NewServer` names them; laws `mvcc.kbSRM_some`, `mvcc.kbWTSupplyM_alloc`.
- **Q1 (a), drafted** (the user's answer; `mvcc/M2StorageDraftSupply.lean`, the plan's "Q1 (a),
  drafted"): the write-back supply `kbWTSupplyM γ.kb` leaves `NewStore`/`newWatchableStore`/`New`'s
  pre (and `mvcc_NewStore_backend(_cmp)`'s) and `physCmp`, and enters `store.Compact.spec`'s pre
  (and `updateCompactRev`/`compactLockfree`'s), handed to the job in `compactJobPre`. Proved: the
  compaction chain against the drafted specs, linked (`mvcc_store_CompactD`, today's axioms), the
  bridge and the exports over `NewStore.specD`, `NewStore`'s changed step (`physCmp_allocD`).
- **Review round 1** (`notes/spec-first-study/m2-storage-review-1.md`): F1, F2 drafted by the user's
  decisions; S1-S5, S8, S9 fixed, S6 rejected (`notes/decisions.md`), S7 superseded, S10 partly.
- **Open, for the user**: Q2, the drafted statements (now with Q1 (a)'s and round 1's).
- **Step 1 on the merged `lean`** (2026-10-30, after Stage P; the plan's "Step 1 on the merged lean"):
  the Supply Draft builds again (raft's `Assumptions` instance); N1 drafted end to end (`apply.AEnvD`'s
  `cmp`, `envAgreeD` with the mode clause, `memberBootD`, `wk_servedD`/`etcd_cache_servedD`/linkv3p's
  `memberWatchD`, new Drafts under `examples/{common,watchkv,linkv3p}` and `cache/v3`); F2's drafts
  dropped (withdrawn by the user); S3'/S5'/S6' done, S1'/S2' moot; the consolidated Q2 list (14
  items, none D22's; the supply's server source pending step 2). Step 2 (restore in compaction mode)
  not started; what it needs is listed there. Full `lake build` passed (11206 jobs).
- **Step 2, restore in compaction mode, drafted** (2026-10-30; the plan's "Step 2: restore in
  compaction mode"; `mvcc/M2StorageDraftRestore.lean`, `etcdserver/M2StorageDraftRestore.lean`,
  imported by nothing, no `axiom`/`sorry`). P4's root cause removed in the Draft: a compacting store
  keeps its closer (`compactRightR`), the jobs reading the fields through an invariant they leave
  when `Stop` returns the scheduler's run token (`storeStopR`). `store.Restore.specM` and
  `watchableStore.Restore.specM` by the mode, with the off-mode laws (`spec_of_specM`: today's specs
  follow at `cm = false`). The supply follows the backend: one stock invariant per backend sharing
  the pool's receipt counter (`srvWTStockInv`, `kbWTSupplyM_of_stock`, `srv_be_swapR`). Questions
  Q4-Q6 for the user. Gaps: `store.restore`'s generalization (the index over a thinned bucket),
  the compaction chain over `storeStopR`, `schedule`'s `Stop`, the apply side's `c ≤ c'`. A Go
  liveness bug found and reproduced: `issues/etcd-restore-pending-compaction-unclosed.md`. Full
  `lake build` passed (11208 jobs).
  **For the collaborator (D22's statements drafted to change, nothing edited)**: the drafts of the
  D22 statements are in the etcdserver Draft, or as text in the plan. Why: restore must now work in
  compaction mode (the user's decision after Stage P), so Q5-4's `cm = false` restrictions go, and
  the supply cannot rest on a discarded part of `E.γbe`.
  - `srvEnvOk`: `d.cm = false` becomes `d.cm = E.cmp` (`srvEnvOkD`).
  - `applySnapshot.specSnap`: `hcm` goes; the compaction revisions `c ≤ c'` and a mode-gated image
    premise are added; the closer is by the mode; the pool becomes `srvWTPoolR`.
  - The walk (`SnapApplyWalk` `:55`, `:291-293`, `:385`, `:391-400`, `:406-408`, `:461`, `:808`):
    the new backend at the old mode, `hRst` over `.specM`, the new backend's stock made before
    `Restore`, `srv_be_swapR`.
  - `SnapApplyDefs` `:66`/`:69`/`:95`/`:181`: `d'.cm = d.cm`.
  - `SnapApplyIsServer:49` and `SnapApplyPost:116-155`: the same.
  - `srvKVCloser` by the mode (`srvKVCloserM`).
  - `restorePre_of_apply`: becomes `restorePre_of_applyM`, proved in either mode, its `sorry` gone.
  - `srvWTPool`, `srvWTStock`, `srvWTPool_alloc`, the take laws (a later credit each) and
    `srv_be_swap` (`srvWTPoolR`, `srvWTStockInv`).
  - `store.Restore.spec`/`watchableStore.Restore.spec` (`.specM`).

- **Review round 3 repaired** (2026-10-30; the plan's "After review round 3"; step 1 converged,
  step 2's first round): F1, the image's compaction records (`mvcc.CmpRecs` with `restore()`'s
  revision, `backend.fkOpenD`, `mvcc.kbRecs` (the records with the compaction-key write right),
  `metaReadSpecR`, `keyImageM`), `restoreImageM`/`Restore.specM` at the records with the resumed
  compaction's hook contract, and the generalized `store.restore` (`specR`; internal and proved, not
  an axiom); F2, the scheduler's payload (`pkg/v3/schedule/M2StorageDraft.lean`: `SchedNames.pay`,
  the job contract's `□ (cd.PDone -∗ schedPay γ)`, `NewFIFOScheduler`'s `Pay`, `Stop` taking it and
  returning the run token; mvcc's payload `stopPayD`; `run`'s jobs unchanged through
  `jobFnSpecD_of`); the second tier (the jobs' share pinned at its objects, `store.Close.specM`,
  `kbWTSupplyM_of_poolR`, a logical mode field in `StoreNames` decided for the switch, laws in place
  of unfolds, sealed bodies). **Q7 for the user**: Q5 (a)'s `c ≤ c'` is false when a member applied
  a client's `Compact(0)` and installs an image with that compaction unfinished; Go issue
  `issues/etcd-restore-scheduled-compact-zero.md` (reproduced). Full `lake build` passed (11209
  jobs).

- **Review round 4 repaired** (2026-10-30; the plan's "After review round 4"; step 2's second round,
  the next is its last): A1 settled by evidence in Lean. The records vocabulary
  (`keyReadLockedR` … `storeBackendTR`, `restoreViewR`; each at no record equal to today's) and
  `restore()`'s two reads over it, proved. `idxCRep_restore_counterexample` (proved): today's index
  invariant `IdxCRep` is false after `restore()` over a compacted image (`restoreTombstone`'s
  header); repaired up to unread headers (`IdxCRepN`, `kiGet_kiNorm` proved); round 3's bucket shape
  refuted (`bucketThinnedAt_counterexample`), the job's `entsCutAt` with `KeyOnceAt` in its place;
  the rebuild's theorem `idxRestore_cutStmt` stated, not proved (pure). `store.restore.specR`
  redrafted, `spec_of_specR` proved, `wp_proofR` not (blocked on the `IdxCRepN` switch and that
  theorem). Found by drafting: the index writer's receipts cannot be refilled from a compacted image
  (`restoreBoundM`, Q8) and the backend's view must be widened at the open (not drafted). A2:
  `resumeHookM` (the walk's unset hook lent), `lockNilSpec`, `bt_lockInNil` proved from the backend's
  nil arm; the batch-lock invariant passes through. Q7's premise: `EtcdServer.Compact.specD`'s
  `1 ≤ r` (`compactableOk_serverD` proved), `compactPropOkD` in `plainLogC`, `recsPos` in the image.
  The chain over the restorable right (`M2StorageDraftChain.lean`; `mvcc_NewStore_backend_cmpR`
  proved), `γx`'s home (`stopPayAt_done` proved), `StoreNamesD.cm`. New Drafts:
  `mvcc/M2StorageDraft{Index,Chain}.lean`, `etcdserver/M2StorageDraftScope.lean`.

- **The approved items switched** (2026-10-30, after review round 5; the plan's "The switch of the
  approved items"): items 1-13, 19, 26, 28 (one spec per read, S1), 29 (its pure vocabulary,
  `mvcc/CmpRecs.lean`), 34, 35 (with S4's margin) and item 4's step-1 text (the supply) are real; the step-1 Drafts, the schedule, Supply and Scope Drafts are
  deleted. **Stopped, for the user**: item 17 (the compaction chain over the restorable right) is not
  provable as drafted: Perennial's loads are not atomic (`StartRead`/`FinishRead`), so a job cannot
  read the fields through `storeStopR`'s invariant, and leasing the eighth for a job's run against
  the run token is unsound; with it the statements over `compactRightR` (item 4's step-2 text, 20, 23,
  24) and item 31 (whose `lockCtxM` only item 17's specs use) stay Drafts (`notes/decisions.md`,
  "M2's storage side: the compaction chain over the restorable right is not provable as drafted",
  two repairs proposed). Item 14 stays a Draft: it is stated over D22's `srvWTPoolR` (item 21's). Item
  27 (the records threaded through `keyReadLocked`…`storeBackendT`, `restoreViewR`) and item 29's
  backend part (the merged compaction-key ghost, `kbRecs`) stay Drafts with item 30, their only users
  being the waiting restore chain.
  **Snapshot-track proof-only changes, for the collaborator** (no snapshot-track statement changed):
  `mvcc/store__Restore.lean` (the new scheduler's payload name `sx` allocated, `NewFIFOScheduler`'s
  `Pay`, `Stop`'s `schedPay` from the closed stop channel, `physOk`'s two new conjuncts at the new
  names), `mvcc/watchableStore__Restore.lean` (the lock's body's `wsWatchFrozen`); the Drafts of the
  snapshot track (`etcdserver/M2StorageDraftRestore.lean`) adapted: `srvEnvOkD` over `apply.AEnv`
  (its `cmp` real), `srvKVCloserM_of_new` and `restorePre_of_applyM` take the logical mode
  (`E.γ.cm`). D22's `RestorePre.restorePre_of_apply`'s `sorry` (`crevFrozen E.γ`) can now be closed by
  `mvcc.isWatchableStore_frozen` once the store's logical mode is known off there (`γ.st.cm = false`;
  `srvEnvOk` gives the backend's `d.cm = false`, the tie is `physOk`'s).

- **Item 17 switched with the lease** (2026-10-30; the plan's "Item 17 switched: the jobs' share
  leased"; `notes/decisions.md`, "M2's storage side: the jobs' share of the fields, leased", repair
  (b), the coordinating agent's internal design). The jobs' invariant has three states (free: the
  eighth and a lease token; leased: half the run token; reclaimed: the run token); a job leases the
  eighth for its run and returns it, the stopper reclaims it after `Stop`. Real: item 17
  (`store.Compact.spec` over `compactRightR`, the chain's internal specs, the `ErrCompacted` barrier
  tracked, `compactBarrier`'s re-scheduling branch dead by the payload), item 4's step-2 text, item
  20 (`WsCloserR.lean`), item 23 (`store.Close.spec` over `storeCloserM`; `watchableStore.Close.spec`
  over `wsCloserM`, NewServer's error paths at `wsCloserM_off`), item 24 (`mvcc_NewStore_backend_cmp`).
  Step 1's `storeStop`/`compactRight` deleted. **Stopped**: item 31 (its `none` arm needs
  `SetScheduledCompact.spec` generalized by the hook's state, not in the approved texts; only the
  waiting restore chain uses it). Full `lake build` passed (11204 jobs); `tcb-report --check` and
  all collections match (766 axioms, 18 sorries).
  **Snapshot track**: no snapshot-track file changed (statement or proof); the Drafts
  `mvcc/M2StorageDraftRestore.lean` (the switched definitions removed, `wsCloserR_split/join` over
  `wsCloserR_iff`) and `etcdserver/M2StorageDraftRestore.lean` (unchanged) build against the switched
  statements. `store.Restore.spec`'s docstring still mentions step 1's `compactRight_of_closer`
  (left for the collaborator).
- **The index at a full revision** (2026-10-30, branch `m2-index`, merged; the plan's "The index at a
  full revision"): the index invariant's compaction level a full revision (`IdxCRepN`,
  `InvIndexCut.lean`), `idxRestore_cut` proved with no premise on how often a revision changes a key.
  **Item 32 switched** (internal), **item 33 dropped** (`KeyOnceAt` and its apply-side obligation).
- **The restore chain, mvcc part** (2026-10-30; the plan's section): **item 18 switched**,
  `store.restore.spec` over a compacted image (the records `r`, the image's entries cut at `r.crev`,
  the index published at the restored level, the resumed compaction through `resumeK`), proved;
  today's text kept as `store.restore.specNC`. `SetScheduledCompact.spec` by the hook's state
  (`lockArmS`). B2 drafted (`etcdserver/M2StorageDraftB2.lean`).
- **The restore chain, backend part** (2026-10-30, branch `m2-backend`, merged; the plan's section):
  **item 29's backend part switched**: the merged ghost (the bit, the flag's and the compaction keys'
  values at the open: `fkOpen`), the records clause `fkOkG` kept by every operation, `fkRd_open`;
  two premises added to the backend's `UnsafeDelete`/`UnsafeDeleteBucket` specs (no compaction key,
  no `meta`). Item 30's records half (`rt_metaRecs`). Item 37's round-4 ghost law refuted.
- **The restore chain, round 2** (2026-10-30; the plan's section; `notes/decisions.md`, "M2's restore
  chain, round 2"):
  - `etc/gen-link.py` emits `raftAsm` itself (the four Links `b1542227ac` edited by hand); every Link
    regenerates to the committed file (read's redundant line dropped).
  - **Item 31 switched** (store level): `batchTxSpecG`'s nil-hook clause (`HN := kbHookNil γ.kb`,
    proved by the bridge, `bt_lockInNil`); `updateCompactRev.spec`/`compactLockfree.spec` by the
    hook's state (`lockCtxM`/`lockBackM`, the approved texts), proved; `resumeHookM` out of the Draft.
  - **Item 30 proved** in the repaired form (`keyCleanRead_of_backendC`, `BackendRecs.lean`): the
    registration unfixed (`dlInit`) lent with the clean read's token, the records' sign a premise.
  - **Item 37 stopped**: designed (the writer's view thin of the log's bucket, `bucketViewL`), the
    refuted widening Draft dropped; implementation deferred to item 15 (twenty files, no consumer yet).
  - **B2**: the glue from a model bound and a run bound (`srvChBound_of_len`, proved); the user's
    `2·MaxTxnOps·N` premise is not sound as stated (nested transactions, no apply-side check, the start
    log); `NewServer.specCompact`'s text drafted for approval (the plan).
  - **B2 by sealed logs** (the user's answer: no `NewServer` premise; the plan's "B2 by sealed logs",
    Drafts `mvcc/M2StorageDraftSealed.lean`, `etcdserver/M2StorageDraftB2.lean`): the image carries
    its sealed log's *persistent* receipt `⧖ (logCh L)`; the restored writer holds a persistent
    receipt (`idxWriterP`) that each index change's Go step raises (`treeIndex.Put`/`Tombstone`
    re-proved at it, `wp_proofP`), so its own later seals carry one again: the induction closes, no
    premise. **For the collaborator (snapshot track; switched 2026-11-02 by the #7-cmp Freeze, `dbImageR`/`srvImageR` retired)**: `dbImage`/`srvImage`
    gain the conjunct `⧖ (mvcc.logCh (kvModel γk A))` (`dbImageR`/`srvImageR`); the `msgSnapC`
    sender (SNAPSHOT-SORRY #7) builds it from its sole writer's certificate (`dbImageR_of_sender`,
    over mvcc's `idxCertR`); `applySnapshot.specSnap`'s pre gains `mvcc.restoreRcptM d ([[], []] ++
    R)` once `hcm` goes, its caller supplying it by `restoreRcptM_of_image`. `EtcdServer.snapshot`,
    `srvSnapStor`, `srvSnapFrozen`, `snapTakenLb`, the registry `ownSnapsMade`: unchanged (raft's
    snapshot has no KV content).
  **For the collaborator (snapshot track; Drafts only, no switched statement changed)**: the restore
  Draft's `Restore.specM`/`watchableStore.Restore.specM` take `restoreRegM d'` (`dlInit` on), the
  contract as a wand from `restoreFixM` (`storeDlReg` on), the clean read at `storeRT ∗ restoreRegM`;
  `storeBackendTR` passes `kbHookNil`. `store.restore.spec` shares one `RT` between its contract and
  its clean read: item 15 needs the contract at `storeRT ∗ dlInit` (a framing law) or the contract's
  token separated (its generalized proof does not use the contract).
  Full `lake build` passed (11211 jobs); `tcb-report --check` and all collections match (766
  axioms, 18 sorries).

## Perennial pin `6da88b280` (2026-10-30, branch `pin-6da88b2`)

The pin `ad74ee4f6` -> `6da88b280` (Perennial `lean`, 54 commits), for `wp_slice_literal_nonnull`
(G2's watch: an empty slice literal is not `nil`; `notes/perennial-changes.md`, "Slices: an empty
slice literal is not nil"). It also brings the Go-semantics changes R1/R2/R5 (integers and floats
are little-endian bytes, integer atomics are byte atomics), plain types with gc's layout at positive
addresses, a heap bounded below 2^47, R3 (unsafe conversions, `uintptr`, `unsafe.Add`/`Slice`),
goose's slice of a pointer to an array, and `sync.Pool`'s trusted `Get`/`Put`.

- **Translations.** `etc/goose.py` with the new translator: no file changed in any project
  (`--check` passes); `etc/gen-init.py --check`: 199 files up to date.
- **What broke**: one cause, four lemmas. A `w64`'s typed points-to is now its 8 bytes
  (`bytesTypedPointsto 8`), not a heap points-to of the value, so `typedPointstoDef_heap` no longer
  rewrites it. The lemmas that two whole `w64` points-tos (or a whole and a part) contradict now
  unfold to the bytes (`simp only [typedPointstoDef_w64, natBytes, bytesPointsto]`) and combine the
  first byte's heap points-tos: `w64Field_excl` (`lease/LessorLemmas`), `w64_ptsto_excl`
  (`cache/v3/InvEtcdTxn`), `ptsto_w64_valid` (`client/v3/WatchRecon`), `mv_w64_excl`
  (`mvcc/MoveVictimsLemmas`). Nothing else: the atomics this repository uses directly are on
  `Bool` (`wp_cmpxchg_suc`), whose instances stayed; Perennial's own `sync/atomic` proofs moved to
  the byte atomics behind unchanged specs. No statement changed.
- **Checks.** Full `lake build` green; `etc/tcb-report.py --check` and every collection match
  (766 axioms, 25 `sorry`s: no change); `etc/api-check.py` and `etc/gen-interface.py --check
  --layout` on `etc/api/raft.txt` pass (no interface change). `etc/gen-link.py`: every mode matches
  its `Link.lean` but six whose differences predate the bump (the script reads nothing of
  Perennial): `--mvcc`, `--txn`, `--apply`, `--read` (the committed files have a `variable [raftAsm
  : go_etcd_io.raft.v3.Assumptions]` the script does not emit) and `--lintest-logkvcompact`,
  `--lintest-logkvsnap` (a docstring wording).
- **Tooling note.** `etc/lean-check.py` with `LAKE_OPTS=--packages=<path manifest>` does not work:
  the server's `lake setup-file` does not get the option and tries to check the pin out in the
  shared `.lake/packages/perennial` (it failed, nothing changed); use `lake build --packages=...`
  on the modules instead.

## G2, the watch with auth on: statements in code (2026-10-30, branch `g2-stmts`)

The approved design (`notes/g2-watch-auth.md`, candidate 4) is in code over named stubs: the six
axioms strengthened in place ((a) `NewStream`, (a′) `dialOk`, (b) `serveStream`, (b′) the stream
interceptors' contract, (c) `streamKeyFromCtx` with two new `streamKeyOf` laws, (h)
`WithCancelValCtx`); `watcher.Watch.spec` with the gated `watchCheckOk` row; the md-indexed watch
registration and its server specs; `clientTokAt`'s `Watcher` (F-W3). Stubs (`sorry -- G2: re-prove
after freeze`): `watcher.Watch`, `watchGRPCStream.run`, `newWatchClient`,
`serverWatchStream.recvLoop`, `isWatchPermitted`, `attemptTokOk_of_watcher`; the trust baseline and
the collections cache-client, cachekv, client, linkv3p, v3rpc, watch, watchkv updated with them (the
user's approval). Departures from the approved text (none trusted): `notes/g2-watch-auth.md`, "In code".

etcd-grove-56's review: `watchSrvOk` carries `srvAuthLb`, so `recvLoop`'s stub statement is
provable as stated; notes and docstrings fixed. The `axiom` skill's reviews (2026-10-30,
`notes/axiom-review/g2-*.md`): (a′), (b′), (h), `streamKeyFromCtx`, `streamKeyOf_none` survive; three
flaws, latent (no proof read the bad cases), repaired with the user's approval: grpc's server drops
`host` (gRFC A41), which `grpcAttemptMd` promised ((a), (b), and the unary `grpcInvokerOk`): `host` is
now a `grpcReservedKey`; `metadata.lowerKey` excluded only ASCII `A`-`Z` where grpc lower-cases all of
Unicode (`AppendToOutgoingContext` false, `streamKeyOf_single` refuted with it): `lowerKey` now
requires ASCII; Go prints `[]` and `[""]` alike: `streamKeyOf_single` takes `v ≠ ""`. Landed
with `authkv-main-skel` (etcd-grove-56's OK). **Frozen** 2026-10-30 (`notes/g2-watch-auth.md`, "The
freeze"). **All six stubs proved** (2026-10-30): `recvLoop`, `isWatchPermitted`, `newWatchClient`,
`attemptTokOk_of_watcher` and `run` (branch `g2p-run`), `watcher.Watch` (branch `g2p-watch`,
`notes/g2-watch-auth.md`, "Proof of Watch"). For `Watch` two frozen statements moved
(`notes/decisions.md`): v3rpc's `createRangeOk` reads the end `"\x00"` as `some []` only (F5, after the
pin `6da88b280`'s `wp_slice_literal_nonnull`), and `watcher.Watch.spec`'s events are of the range
with an empty key read as `"\x00"` (`OpFull.watchNorm`, the user's decision). Next: authkv's `Work`
over the watch.

**Repair: `srvKVFacts` in either auth mode** (2026-10-30, branch `g2-kvfacts-on`; the user's
approval; `notes/decisions.md`, "G2's freeze: `srvKVFacts` in either auth mode"). The frozen
`Watch.spec`'s premise held each member's auth-off `srvKVInvs`, which no auth-on member has. Now
`client.srvKVFacts V := ∃ on γr, srvKVCoreM on V.R.E γr ∗ …` over the server's narrow KV core
(`ReadOn.lean`); the firing law is the server's `srvKVCoreM_fire` (both modes; `client.watch_fire`
gone); `srvLogsSmall_of_receipts` gives `watchAddrFacts`'s `srvLogsSmall` in any mode;
`srvKVInvs_of_read`/`storeSmall_of_read` moved to the server (`InvRead.lean`). Spec texts unchanged,
premises only weaker; no axiom or `sorry` added (baseline and every collection unchanged). authkv's
`Main` gets `srvKVFacts` from `memberUpOn`'s `isServerReadM true` (`srvKVCoreM_of_readM`,
`srvKVFacts_intro … true`).

## authkv's `Main`: a skeleton of statements (2026-10-29, branch `authkv-main-skel`)

Spec-first (`notes/authkv-main-plan.md`): `Main.wp_proof` over its callees' drafted specs, each a
named stub (`sorry`): `Work` (a principal's workload), `newUserClient`, and the history invariant's
laws (`Hist.lean`: `akHist_writeAu`, `akHist_readAu`; `stateHistOk_step`, `akHist_alloc` proved).
`Main` itself is still a `sorry`, as before. Two review rounds are done. Statements in:
`akAuthFixed`'s write half over `SetUp`'s frozen history (`akAuthFixed_write`, proved);
`common.Collect.spec` general in a per-event fact (watchkv and linkv3p through
`common.wp_Collect_plan`); `reqCtx`'s timeout context with no outgoing metadata (over
`context.WithTimeoutBackgroundMd`, as `SetUp`: `WithTimeoutBackground.wp_proof` stays proved).
Round 3 (2026-10-30, branch `authkv-r3`, candidate 1): F-S1 by a Go change, the checker tolerates
a repeated set-up put (`SetupWrite`, proved; `CheckHistory`'s `histOk` gains the disjunct); the
history invariant over the whole log, without `setupRev` (`evHistOk`, `akHist_alloc` proved,
`opHistOk_setupPut` and `akHist_setupAu` proved over the `akHist_writeAu` stub; `evHistOk`'s set-up
disjunct leaves out the event's kind, which no `opHistOk` of a put can show of an arbitrary state:
the reader shows it); the read half: `akAuthFixed`'s read row an update at masks over `akReadMask`,
`akAuthFixed_alloc` proved from the server law `isServerReadM_tie` (`ReadOn.lean`) and
`authStateAt_setup`. Round 3's review (F1-F6, 2026-10-30): `setupRev` dropped (the user's choice:
`CheckHistory(evs, endKey)` checks every event, `SetUp` returns only `ok`); `Work.spec` ties its
watcher to the member (`V.addr`, `V.mem`, `V.nm = 1`, `V.R.s/E`, `V.kst`); `Main`'s glue laws
proved in `Hist.lean` (`revEvents_setupPut_put` under `kvLogOkTo`, `stateHistOk_boot`,
`opHistOk_putKey`/`opHistOk_endPut`, `histOk_of_evHistOk` moved from `Drafts`); the read law's
mask a server definition (`authTieReadMask`, `authStateAt_setup` restated over it). Open before
the freeze: the watch spec (G2), the other round-2 items.
The trust base gains the stubs' two `sorry`s (`Work.wp_proof`, `newUserClient.wp_proof`).

Proving the stubs (2026-10-30, branch `authkv-hist`; the plan: `notes/authkv-main-plan.md`, "Proving
the stubs"): `newUserClient` proved (its `sorry` gone). For `Work`: `WorkAuth.lean` (the principal of
an attempt, `akOut`/`akTokSeen`; a write told its grant was granted at `setupSt`,
`akOpGranted_of_grant`; reads and the refused watch at `setupSt`, `akRead_granted`,
`akWatch_c_refused`). The auth model's simple token now has a prefix with no space
(`auth.tokPrefixOk`, decisions.md "The simple token's prefix has no space"): the server's
`TrimPrefix(token, "Bearer ")` leaves an issued token unchanged (`tokIssued_trim`); the served
`Authenticate` owes it (C1's A4-A5). `Work.spec` gains `auth.modeTag V.R.γ.tag (.on γa)` (the watch's
verdict is at the tagged mode; `Main` has it from the member's start), and `Work.wp_proof` takes the
builders' and the watch's specs and `WithTimeoutBackgroundMd` (Link regenerated). **`Work` proved**
(2026-10-30), T4 included since 2026-10-31: `then_commit_nested_refused` (`WorkCalls.lean`) states
that `Then(OpTxn(nil, [OpPut(c/who/t3)], nil))` returns the builder and its `Commit` replies with an
error, proved over `txn.Then.spec`'s nested operations (`opTAtC_opTxn`), `client_txn_on` and
`reqPerms_irrTxn_nestedPut` (`t4M_not_granted`: the nested put needs a write on `c/...`, which no
principal has). Its statement gained `hwho : who ∈ principals` (2026-10-31): `Commit`'s size premise
(`txnSizeOk`, 2026-10-30) postdates T4's statement, and without a bound on `who` the key `c/who/t3`
is unbounded; T1-T3 get their bound from `hwho` the same way (`keyOfK_principal_le`, moved to
`WorkCalls.lean`). `Work.spec` gains `errors.AsTarget EtcdError` (as `Main.spec`).
The per-call lemmas are in `WorkCalls.lean` (`work_put`/`_delete`/`_get`/`_commit`, the last now also
giving the reply's responses, `txnReplied_facts`; T1's reads in `[a, b)`, `t1_reads`); the refused
watch's events refuted by `akWatch_c_refused`. The authkv results now reach G2's `streamKeyOf_none`
and `streamKeyOf_single` (reviewed, approved axioms; `notes/audit.md`), through the watch. **`Main`** (2026-10-30): `ak_alloc` proved (`MainAlloc.lean`); the started member now exports its auth store's cost field and the TLS fallback off (`memberUpOn`; blockers 3, 4), and the serve step's KV and Auth half is proved (`ak_served_kv`, `MainServe.lean`, over `etcd_kv_auth_served_on`, proved 2026-10-31: see "C1's A4 and A5"); `Main.wp_proof` is proved up to the workloads (`SetUp`, `newUserClient` for root, u and v, the four `Work`s under a wait group, root's last write (`client_Put_on`, `akHist_endAu`), root's watch, `Collect` and `CheckHistory` (`RootWatch.lean`: `root_resp`, `histOk_of_collected`), u's watch and its `Permitted` checks (`u_resp`); **`Main.wp_proof` proved (2026-10-31)**, the result resting on `startServer` (pending), `etcd_kv_auth_served_on` (A5) and the server's apply/raft-node `sorry`s; `authkv_Main` now takes `authkv_startServer`'s premises, `auth.ValidSpec` and `authSchemaSrv`; both were false, fixed 2026-11-12 by auth-schema-fix: `ValidSpec` deleted, `authSchemaSrv` restated); the serve step's watch half too (`ak_served_watch`: `watchAddrFacts` with auth on, over G2's mode-generic `srvKVFacts`); T4 proved (2026-10-31); `Authenticate`'s registration is C1's A5; `notes/authkv-main-plan.md`, "Main: what blocks it". Open:
`Main`.

## Repair, Stage P: the clients' proofs (2026-10-30, branch `repair`; final)

**Verified.** Over raft's unified API, every `sorry` Stage F left in etcd's server and examples/raft/kv is
proved, each once (tracks S-0, S-C, S-D, S-E, S-A, K-a/b/c), and the two `schedule` `Stop` proofs Stage
F's T1b left outside the list. examples/raft/kv: no `sorry`; `raft_kv_porcupine_safe` byte-identical to
origin/lean's. The downstream server examples (common, putget, putget3, putgetc, linkvtxn, linkv3p,
authkv, watchkv, cachekv, k8setcd3) repaired; k8sdaemonset and k8s's apiserver storage unchanged.
Full `lake build` green; `api-check`/`gen-interface --check --layout` for raft clean (0 new).

**The SNAPSHOT-SORRY list** (the user's "snapshot branches sorry"; `notes/raft-unified-plan.md`,
"Repair: snapshot sorries"): #1 `rn_ready_recv` (snapshot `Ready`), #2 `rnApplyTok_recv` (snapshot
payload), #3 `raftNode.start` (the `Ready`-snapshot branch), #6 `isRaftNodeIfc_of_isNode` (the snapshot
`Advance` clause), #7 `applyAll` (msgSnapC merge, both modes), #8 `run` (the snapshot payload's job, both
modes), #9 `EtcdServer.snapshot`, #10 `SnapTakeProof` (reaches no root), #11 (new in stage P, P7)
`snapshotIfNeededAndCompactRaftLog`'s snapshot-due branch. #4/#5 (`processMessages`' `MsgSnap` side) were
proved. What each reaches among the server's exported results (12 of its `Results.lean`'s 164 roots
reach a `sorry`, all of them snapshot ones):
- `node_contract_ifc`, `server_raft_node_start`, `server_new_auth_on` (and the composites): #6.
- `applyAll_model`, `server_apply_all_on`: #7, #9, #11.
- `server_run(_on)`, `server_start(_on)`, `server_Start(_on)`, `start_gives_views`: #1, #2, #3, #7, #8,
  #9, #11.
The downstream examples' collections reach the same through `server_new_auth_on`/`run`.

**Inherited `sorry`s** (already on origin/lean; "Repair: sorries inherited from lean"):
`NewServer.wp_proofCompact`, `EtcdServer.processInternalRaftRequestOnce.wp_proofCompact`,
`restorePre_of_apply`'s compaction case (no root), `Type'_into_val_typed`, `Type'_typed_pointsto`,
`authkv.Main.wp_proof`, `k8setcd3.client_ctx_field`, `k8setcd3.revRoom`, `kubernetes.kvIs_ne_null`.

**Trust base.** `etc/tcb-report.py --check` vs the old baseline: exactly +`ccDecodeV2_nil` (user-approved),
−the `EtcdServer.snapshot` axiom (a theorem now), + the SNAPSHOT-SORRY roots; baseline updated.
Collections: `raft`, `kv`, `server-raft` updated with those items only; `kvreconf` added (18 axioms, no
`sorry`). **Coordinator-approved while the user was away, for the user's review:** 13 collections also
gained axioms already in the global baseline: `authkv`, `cachekv`, `k8setcd3`, `linkv3p`, `linkvtxn`,
`putget`, `putget3`, `watchkv` gained `proto.MarshalConfChange.wp_proof`,
`proto.MarshalConfChangeV2.wp_proof` (raft's linked node path, `ApplyConfChange`/`Propose`, in place of
the removed dynamic specs) and `storage.storage.Release.wp_proof` (`EtcdServer.snapshot`'s linked
callees: a theorem now, its callees' axioms count though its proof is #9); `server`, `snapshot` the two
`MarshalConfChange` ones; `m2` `proto.CloneSnapshot.wp_proof` and `storage.storage.Release.wp_proof`
(the snapshot theorem's callees).

**Statement changes during the proofs** (P1-P11, `notes/raft-unified-plan.md`, "Repair: Stage P changes";
the trusted ones coordinator-approved while the user was away, for the user's review): P1 `dvView_cc`'s
no-`RemoveNode` premise (internal); P2 `rnEnvOk`'s message clause assumes not `MsgSnap` (trusted premise
weakened); P3 `rnReadyData` += `rnCeFrozen` (internal); P4 `node_contract_memstor` += `memStorLock`
(trusted premise strengthened); P5 `rnAppendRight` += `rnConsec` (trusted conclusion's precondition); P6
`isServerApplyAll` drops the never-delivering msgSnapC clause and the run-length bound (trusted
precondition weakened); P7 `snapshotIfNeeded…`/ModeSpecs to the no-snapshot path, SNAPSHOT-SORRY #11, the
strong forms kept as `specFull*`; P8 `srvSnapState`'s frozen parts moved to `srvSnapFrozen` (exported
`applyAll_model` equal to lean's there); P9 `NewServer` += `γ.rule = srvRule (W64 0) γ.boot` (replacing
`γ.dyn = false`); P10 `srvBuilt`/`isServerBuilt` drop the run-length bound; P11 the schedule package's
`donecInv` carries the last job's `Post` (`donecCarry`, internal). Downstream examples:
`γ.dyn = false` → `γ.rule = srvRule (W64 0) <boot>` in their premises and common's specs,
`rnStopOkStarted`/read credits dropped. Missing raft `Assumptions` instances added outside the
server's Results closure (Stage F's pattern): `ServerKVOn`, `AuthService`, `AuthTieRead`, `txn/Results`,
client/v3's `WatchFire`, `KVServiceOn`, `InvServerKV`, `AuthServiceOn`, `ResultsOn`, authkv's
`SetupInv`/`ClientOn` (the exported results of `txn/Results` and client/v3's `ResultsOn` take the
instance argument, implied by the server's `Assumptions`). `SnapRecvFacts.snapRecv_image` lost
`hstat : γ.dyn = false` (the field gone; nothing imports it).

**Remaining work: snapshot verification after the merge into `lean`.** Prove the SNAPSHOT-SORRY list
(#9/#10 first: lean's `SnapTakeProof`, rewired over `srvSnapStor`/`srvSnapFrozen`), with the open
problems recorded in the plan (P8, "Repair: Stage P progress"): `applyAll`'s stopping arm needs an "or
stopping" form of the frozen state (in `run`'s `InvRun` too); entry 0's frozenness at `ai = 0` (from
`NewMemoryStorage`'s `memLog 0 □ [zero]`); `specFull`'s `storage.releaseOk` and `ai ≤ ciEff` at
`applyAll`'s call (nothing gives `releaseOk`; `run`'s `ciJ` gives the opposite direction). Then the merge of
`repair` into `lean`.

## Repair, Stage F: the clients' statements (2026-10-30, branch `repair`)

The server's and kv's statements in final form over raft's unified API (D1-D5), every broken proof
`sorry` with its old body in a `REPAIR-OLD` comment: the server's `Results`/`Link` and kv's
`Results`/`Link`/`AdequacyLinked` build. kv's `RemoveMember` removed (D4, Go included).
`MemoryStorage.Snapshot.spec` strengthened (never errs, the whole clone). D2 decided: snapshots
allowed, the server registers them, the snapshot-only branches closed by marked
`SNAPSHOT-SORRY`s (to prove after the merge into `lean`), `EtcdServer.snapshot` a theorem (no
longer an axiom), `NewServer` without run-length premises. Found on the way:
`nonissues/etcd-cluster-version-stale-proposal-downgrade.md`. The statement changes, the findings
and the sorries by stage P track: `notes/raft-unified-plan.md`, "Repair: Stage F statements",
"Repair: Stage F sorries", "Repair: Stage F revision, snapshots allowed", "Repair: snapshot
sorries".

## Stage R, raft side: StartNode, readyFits, nodeConfig ⊢ confAt (2026-10-30, branch `repair`)

R2, R3, R5 of the repair design (`notes/raft-unified-plan.md`, "Spec changes during the repair,
raft"): one `cluster_alloc` with or without a bootstrap log (per-voter `nodeBoot` tokens with one),
`StartNode.spec` proved (`setupNode` restored over `RawNode.Bootstrap`), `readyFits_intro` (with
`γ.bootLen` from the allocation), `nodeConfig_confAt` (`nodeConfig` moved to `InvNodeRule`),
`confAt_skipped`. Raft's `Results` build with no `sorry`; `wp_StartNode`'s axioms are
`wp_RestartNode`'s. Interfaces regenerated, `api-check` and `--layout` clean. The boot form gives no
`joinAuth` (protocol limitation, logged). The server's new-cluster path can now be repaired over
`StartNode.spec`.

## backend-cmp: Probe repairs (2026-10-30, branch `backend-cmp`)

The user's decisions after the Probe (`notes/spec-first-study/backend-probe.md`;
`notes/backend-cmp-plan.md`, "After Probe"), carried out:
- **P1**: `store.Compact.spec`, `store.updateCompactRev.spec` and `store.compactLockfree.spec` give
  back `mvcc.hookIs γ P f` in every case (in the post's common part, after `storeRT γ`);
  `updateCompactRev`'s proof keeps the writer's fragment instead of dropping it. No other caller.
  (`writeView.Put`/`DeleteRange`'s same drop is left for later.)
- **P2**: `mvcc_NewStore_backend_cmp` exports `mvcc.retiredAt γ 1` (its client retires a reader for
  its `storeRT γ`: `storeReader_retire` with `storeStop_open`'s pin); the internal
  `mvcc.NewStore_backend` now keeps `NewStore.spec`'s `retiredAt γ (nJobRd (some d))`;
  `mvcc_NewStore_backend`'s statement is unchanged (its proof drops it).
- **The 19 laws** behind the Probe's cross-package unfold sites 1-14 and 16-20 (list in the plan):
  14 in backend (`backend/ClientLaws.lean`), 5 in mvcc (`mvcc/InstanceLaws.lean`), each a module
  of its own so the packages' other modules did not change. Sites 15, 21, 22 stay, as the report
  justifies them (schema's constants, `KBReal`'s record structure, Perennial's `actualMaxReaders`).
- **For the collaborator (D22)**: `SnapApplyWalk.applySnapshot_walk` now takes the constructor's
  post through `backend.newPostK_named` (`iNamed`; `Hdl`/`Hncmp` renamed `HnDl`/`HnFk`) and
  `kbNoCmp` through `mvcc.kbNoCmp_some`; no D22 statement changed. `SnapApplyDefs`' own
  `kbRT_some` (a `rfl` about mvcc's `kbRT`) duplicates the new `mvcc.kbRT_some`: it can go.

## Question 5: stage 6, the close (2026-10-29, branch `backend-cmp`)

`notes/backend-cmp-plan.md`, "Stage 6, the close". Done, but for the `axiom` skill's check of
`storage.OpenBackend` (another agent's):
- **New export `mvcc_NewStore_backend_cmp`** (`mvcc/Results.lean`; its text for the user's review):
  `mvcc_NewStore_backend` at `hcm : d.cm = true`, the pre's guarded `fkV` given as
  `backend.fkV d.γB true`; the post adds `storeCmp γ` and gives the compaction right at `-1` with
  `storeStop` (`compactRight_of_closer`) in place of `storeCloser`/`crevUB`, the readers'
  count `nReaders - 1`. So `mvcc_store_Compact`'s premises on the store are its post's: the
  compaction's results hold of a store built over a compacting real backend. Proved by linking (no
  new lemma); `#print axioms` the same 1157 as `mvcc_NewStore_backend`'s, no `sorryAx`.
- **`WiringDraft.lean` deleted**: nothing imported it, and none of its names is used elsewhere
  (its statements are superseded by their homes in `InvStore`/`ContractLaws`/`BackendBridge`;
  docstrings still say "the Draft's X" for the history).
- No package API list covers mvcc or storage (`etc/api/` has raft only): no interface to regenerate.
- Next: Test and Probe (the user's order), then Freeze and stage 5.

## Question 5's core stage, parts (2)-(4) (2026-10-29, branch `backend-cmp`)

`notes/backend-cmp-plan.md`, "Core stage, parts (2)-(4)". **The flip is done:** `kbCmp kb := kbCmpM
kb`, so `storeCmp γ` holds of mvcc's assumed backend and of a real backend in compaction mode
(`KBReal.cm`). The compaction's proofs (`updateCompactRev`, the job `scheduleCompaction`,
`checkPrevCompactionCompleted`, `compactLockfree`, `store.Compact`) run over the store's own contract
(`isKeyBackendG_cmpOn`): its reader token (`storeRT`, lent by `store.Compact`'s caller; the job's from
the compaction token), write-back tokens from the supply and the functions' own receipts, the
safe-range slot (`kbSR`/`kbSRh`, now in the store's contract), the write right through `mwInv`, the
lock resource through the registration. A compacting real store's contract is
`storeBackend_of_backendC` (the new bridge, the backend's registration fixed to the store's deletable
keys); `NewStore_backend` fixes the registration by the mode.
- **Exported statements changed** (flagged for review): `mvcc_NewStore_backend`'s pre gains
  `□ (⌜d.cm = true⌝ -∗ backend.fkV d.γB true)` (the plan's `fkV`, guarded);
  `mvcc_storeBackend_of_backend` gains `(hcm : d.cm = false)` (not in the plan: forced by the flip,
  Q5-1's "the old bridge for non-compacting stores"). `mvcc_store_Compact`'s text is unchanged; it
  now means a compacting real store too. Internal: `store.updateCompactRev.spec` lends `storeRT γ`;
  `store.restore.spec`, `rangeEvents.spec` take `SR SRh`.
- **D22 (the collaborator's)**: proof-only changes, `SnapApplyWalk` passes `hcm'` to
  `storeBackendT_of_backend`, `BuildLemmas` passes `rfl`; `server_kv_backend` discharges the guarded
  `fkV` from `hcm`. No D22 statement changed.
- **Left for stage 6**: an exported result over a compacting real backend (the chain
  `mvcc_NewStore_backend` at `d.cm = true` with the compaction specs; nothing more to prove for it, a
  few lines of linking), deleting `WiringDraft.lean` (its remaining Draft statements are superseded),
  and the `axiom` skill on `storage.OpenBackend`. Then Test and Probe (the user's order).

## Question 5's core stage, part (1) (2026-10-29, branch `backend-cmp`)

`notes/backend-cmp-plan.md`, "Core stage, part (1b)-(1d)". `kbCmp` is still `kb = none` (the flip,
parts (2)-(4), remain), so the compaction's results still hold only of mvcc's assumed backend.
**For the collaborator who owns D22** -- the D22 statements and definitions this part changed, all
approved by the user (Q5-3, Q5-4, review round 16's M1):
- `mvcc.store.Restore.spec` and `mvcc.watchableStore.Restore.spec`: the pre's
  `⌜∃ d, γ.kb = some d⌝` is now `⌜∃ d, γ.kb = some d ∧ d.cm = false⌝ ∗ ⌜d'.cm = false⌝` (no restore in
  compaction mode, for the old store and the new backend).
- `srvEnvOk` (`InvApplier.lean`): its `∃ d …` gains `∧ d.cm = false` (last conjunct; the two
  destructurings in `EtcdServer__apply.lean` take `-`).
- `EtcdServer.applySnapshot.specSnap` and `applySnapshot_walk`: `(hcm : d.cm = false)` after `hkb`.
  The walk builds the received backend's record with `cm := false`; `snapWalkPost`'s pure facts and
  `srvSnapApplied`'s carry `d'.cm = false` (after `d'.gx = gx`, resp. `E'.γ.kb = some d'`);
  `snap_isServer` takes it. `srvSnapApplied_of_walk` is unchanged.
- `NewServer`'s proof (statement unchanged): its store, and the apply environment, at
  `{ d with cm := false }` (`bootOk`'s `d` is of unknown mode); `isBackend_cmOff`, `plHookRO_cmOff`,
  `keySized_cmOff` (`BuildLemmas.lean`) convert `d`'s facts. `server_kv_watchable_of` builds the store
  at that record (no `hcm`); `server_kv_backend`, `server_kv_watchable`, `server_kv_backend_hooks`
  take `(hcm : d.cm = false)`.
- `bootBackend_of_newPost` also gives `backend.srSlot b` (dropped by `NewServer`).
- Unchanged: `poolBody`, `restore_switch`, `restore_finish` (the key is in `compactRes`, which
  `store.Restore` builds for the new names with an empty slot).

## The auth-mode merge: one server spec for both modes (2026-10-29, branches `auth-mm`, `auth-bound`)

The plan is `notes/auth-mode-merge-plan.md` (its "Progress" is the log). Decided: one spec per
function, the mode the environment's (`E.authOn`, `.any` excluded), the exported pairs merged.
Merged: `snapshotIfNeededAndCompactRaftLog`, `setAppliedIndex`, `setTerm` (on `lean`);
`AuthInfoFromCtx` and the six guards above it, the binding gated by the mode (branch `auth-bound`;
`notes/decisions.md`, "`AuthInfoFromCtx`: one spec, the binding gated by the mode"). Step 5
(the request path, branch `auth-req`): design D is in. A write's update with auth on is told its
grant when it fires (`kvAu1G`, `writeGrantG`; v3rpc's `kvDepOwnOn`; "The write's update told its
grant"). Merges A, C and D are in: the request path (`parseProposeCtxErr`, `processInternalRaftRequestOnce`,
`raftRequest`, `doSerialize`, `Put`, `DeleteRange`, `Range`) has one spec each at `E.authOn`, with the
former pairs as corollaries in `ModeSpecs.lean` (decisions, "The request path in the environment's
mode"). 5a carries the write's grant through the client's `On` results (`clientOpAuOn`). 5b (branch `auth-5b`, in progress): the admin requests' permission is a client's update of
an auth history `kvInvOn` keeps half of (`histAu`; decisions, "The admin requests over a client's
view of the auth history"), through the server, the Auth gRPC layer and the client's Auth wrappers;
authkv's `SetUp` (its auth half) proved over it, returning the history frozen at `setupSt r`,
published, over the new trust-boundary axiom `context.WithTimeoutBackgroundMd` (the set-up's
context has no outgoing metadata; the user's choice). F-S2 part 1 is in: the axiom
`etcd_noOtherRefusal` (approved; `api/v3rpc/NoRefusal.lean`, with `noOtherRefusalAt` in `InvGrpc`),
not yet read by the attempt contract, so no result rests on it; part 2 (the auth refusals' identity
in the error branches) makes `etcd_noRefusal` a theorem (superseded 2026-12-17: both axioms deleted, the in-process users on the table flag, #92). Then `applyEntryNormal`'s variant families, which block `apply` and the
chain above it (drafts on branch `auth-mm-apply-wip`).
H5 (branch `h5-tie`, 2026-10-30): the auth store's history capped and tied to the committed log
(`authHistTie`, in `srvKVInvsOn`; decisions, "H5: the auth history's cap, tied to the log"), with
authkv's read law `authStateAt_setup` (`AuthTieRead.lean`) proved; full build, trust base unchanged.
`Main`'s read half can now take the law from the tie instead of a premise.
Step 6, `applyEntryNormal` (branch `fam-merge`, 2026-10-30): one parametric `apply.Apply.spec`
(its three old forms corollaries); with auth on, `NewServer` builds the uber-applier's latest-state
contracts once (`srvUberOn`, in `srvKVInvsM true`, from the kit `uberKitM`); `applyEntryNormal.spec`
merged (the old pair `ModeSpecs.lean`'s `specOff`/`specOn`), linked over `.spec`s;
`server_apply_entry_normal_on` gone (decisions, "Step 6: one `apply.Apply.spec`"). Next: steps 3-4
(`apply` … `Start` merged), now unblocked.
Step 3, `apply` and `applyEntries` (branch `apply-mm`, 2026-10-30; the user approved candidate 2
after one review round): one spec each at `E.authOn` (the old pairs `ModeSpecs.lean`'s
`specOff`/`specOn`, the off corollaries deriving `E.authOn = false` from the server's view), one
`wp_proof` each by cases on the mode over the two old proofs (`wp_proofOff`/`wp_proofOn`);
`server_apply_on`, `server_apply_entries_on` gone (`server_apply_all_on` takes `applyEntries.spec_on`).
`applyAll`'s proofs only change the callee they take. Next: `applyAll`, `run` (both carry the
SNAPSHOT-SORRYs #7/#8: after the snapshot verification), then `start`, `Start` (step 4).

## Two compaction-path axioms refuted (2026-10-29)

The `axiom` skill, run from the backend-compaction stage (`backend-cmp`):
- **`mvcc.kbNoCmp_metaNone` is false** (`notes/axiom-review/nocmpread.md`; counterexample on branch
  `axiom/kbnocmp-metanone`). Its premise does not tie the reader to the backend, so one backend's
  no-compaction token says every reader finds no compaction, for good. Go finds one after the
  store compacts. Its two uses (`store.restore`) are true instances; 21 exported results rest on it.
  **Not fixed on `lean`:** the fix is the compaction keys' tracked absence in the backend model
  (the axiom deleted, `backend-cmp` `2e49ff1aa9`), which comes with a merge of `backend-cmp`.
- **`storage.OpenBackend` is false as documented** (`notes/axiom-review/openbackend.md`;
  counterexample on branch `axiom/openbackend`). A `QuotaBackendBytes` whose 110% exceeds bbolt's
  `MaxMapSize` makes `newBackend` panic in any environment. **Fixed:** `openPre` takes
  `openMmapOk cfg`, a new pure premise of `NewServer.spec`/`specCompact`/`specM` and passed through
  D22's `applySnapshot.specSnap`/`applySnapshot_walk`/`srvSnapRO`. The examples discharge it (quota 0).
  The etcd side is in `nonissues/etcd-quota-backend-bytes-mmap-panic.md`.

## Two bbolt axioms refuted (2026-10-29, on `lean`)

The `axiom` skill's review of the bbolt axioms (`notes/axiom-review/bbolt.md`): **`backend.ownWTxG_fill`
is false**, with a counterexample proved: `examples/axiomcx/bboltnan`'s `Run` sets a bucket's
`FillPercent` to NaN, puts 70000 keys and commits; the axioms prove it returns
(`Proof/.../examples/axiomcx/bboltnan/Run.lean`, no `sorry`), Go panics in `Commit`
(`inode overflow`, amd64; `nonissues/bbolt-fillpercent-nan.md`). **`bbolt.Bucket.Put_kv` is false**
too (with `Commit_kv` and the cursor specs), by two earlier `issues/` reproductions
(`bbolt-max-value-size-unusable`, `bbolt-large-values-leaf-unreadable`) not yet reflected in the
axiom. Neither reaches etcd (it writes `FillPercent = 0.9` and bounds requests at 1.5 MiB), but
every result through the backend's writes rests on both. Not fixed: the report proposes
restatements, awaiting a decision. The rest survived the attacks listed there, including a
differential fuzzer (`etc/spec-test/bbolt-diff`, 24000 runs). `notes/audit.md`'s two rows updated.

## The Perennial pin `ad74ee4f6` in the DaemonSet branch: the Goose blocker gone (2026-10-28, branch `worktree-k8s-pin-ad74`)

`origin/lean` (`20bd2a6337`, the Perennial pin `ad74ee4f6`) merged into `k8s-daemonset-proof`
(`e49167526d`), on branch `worktree-k8s-pin-ad74`. The pin has the Goose fixes the branch waited on,
so the branch can merge into `lean`: CI's checks pass.

- **The hand patch is gone.** `Code/k8s_io/client_go/util/workqueue.lean` is again Goose's output
  (`e549a845a`, `ad74ee4f6`: an excluded method gets no unfold; a generic type's method set in its
  own type parameters); `etc/goose.py --check` passes for every project.
- **`queue[T].Pop` translated again** (`a56246e8a`: R4 no longer flags `*new(T)`), its proof back
  (`queue__Pop.lean`, unchanged but for the binders).
- **C2 closed**: the promoted-method exclusions dropped from `workqueue.toml` (`21c6ea377`), the 14
  promoted methods proved, each a forward to the embedded queue's (`delayingType.<M>` over
  `Typed.<M>`, `rateLimitingType.<M>` over `delayingType.<M>`). The work queue's `Link.lean` has no
  `links_pending` now: `wp_NewTypedRateLimitingQueueWithConfig`, `AddRateLimited`, the waiting loop
  and the rate-limiting queue's `Get`/`Done`/... are linked.
- **The deferred variadic call** (`87c564ff5`: `defer` passes the variadic slice): three `sorry`s
  gone, `waitingLoop`'s two returns and `cache.deferred_HandleCrashWithLogger` (deleted; the
  listeners' `pop` and `run` take `HandleCrashWithLogger`'s boundary spec, as `waitingLoop` does).
  `chunk0`, `pager` and `daemon.lean` regenerated with it.
- **C8 closed**: `apimodel.copyObject` proved (`o.DeepCopyObject().(object)`: `DeepCopyObject`'s
  boundary spec per API type, and each pointer type's membership in `object` by `go_type_set`; the
  fix, `8ef540a62`/`d30f71f36`, was already in the previous pin); linked in the model's `Link.lean`.
- **Fixed in Perennial, workarounds still here**: D2/G3's `pkgRef` substitution (`e5e31069a`; the
  controller's D2 exclusions and their body hypotheses, `Spec/**/*_body.lean`, remain), C4's `min`
  (`0227e444b`; `Backoff.Next`, `Transaction` names only), C1's range over a string
  (`isWellFormed` names only). D2's 15 body hypotheses checked at this pin: with the exclusions
  dropped (a scratch run of `etc/goose.py`, reverted), each generated `X.impl` is byte for byte its
  `X.body`. Next for phase 5: drop D2's exclusions and discharge the body hypotheses by the
  generated unfolds.
- Merge conflicts (`etc/gen-link.py`'s modes, `etc/goose.py`'s usage, the TCB baseline, this file)
  were unions. The superseded section is in `notes/status-history.md` ("`lean` merged into the
  DaemonSet branch: three Perennial pins, and a Goose blocker").

## The DaemonSet controller, first round: S1's invariant and the controller's leaves (2026-10-28, branch `k8s-daemonset-proof`)

Phase 5's first round (`notes/k8s-daemonset-plan.md`, phase 5), under D51 (no new axioms; gap D2's
bodies and the boundary callees are hypotheses of the proofs). **Not linked yet**: the controller
has no `Link.lean`, so these proofs are checked by the build but no result uses them.

- **S1, pure** (`daemon/S1Model.lean`, `S1Steps.lean`, `RvLemmas.lean`, proved): S1 over the
  model's state, the accounting invariant `acct` (each pod of the DaemonSet added at a version the
  pod informer has reached, or covered by the consistency store's record, or pending: `pendOf P`,
  keyed by pod key and version), and the steps of a sync that keep `s1Ok` (`create_step` for a
  claimed node, `wrote_step` for the `WroteAt` of the created pod's version, `noeffect_step`).
  There is no step for an ambiguous create: `ambiguous_create_breaks_S1` reaches the duplicate
  pod by the model's own operations (`issues/k8s-daemonset-ambiguous-create-duplicate-pod.md`).
- **S1, in Iris** (`daemon/S1Inv.lean`): `s1Inv` holds the API state's clients' half, the
  consistency store's state, a pod-informer version `L` (`infRvLb`), the pending creates (ghost
  map, each holding its goroutine's permit) and the claimed nodes, with `s1Ok`. The controller's
  predicates (`daemon/Defs.lean`: `isDsc`, `infAt`, `onWriteFnOk`, `dscReaders`) are written,
  for `NewDaemonSetsController`'s spec (not proved); `isDsc` takes a `QItem GoString` instance
  not built yet.
- **Proved** (Spec + Proof): `RealPodControl.createPods` (over gap D2's body hypothesis; the pod
  at any fraction), `ControllerExpectations`' methods and `NewControllerExpectations`,
  `ControlleeExpectations`' (`ExpDefs.lean`: only what makes every call return, S1 does not need
  the counters), `ExpKeyFunc`; `pkg/api/v1/pod`'s `GetPodCondition{,FromList}`,
  `GetPodReadyCondition`, `IsPodReady{,ConditionTrue}`, `IsPodPhaseTerminal`, `IsPodTerminal`;
  component-helpers' `getFilteredTaints`, `TolerationsTolerateTaint`,
  `FindMatchingUntoleratedTaint`, `nodeaffinity`'s `extractNodeFields`, `nodeSelectorTerm.match`;
  daemon util's `GetTargetNodeName`, `ReplaceDaemonSetPodNodeNameNodeAffinity`; `tools/cache`'s
  `MetaObjectToName`, `NewStore`.
- **`sorry`s closed after the merge of `lean`** (2026-10-28): `getPodsLabelSet` (the map copy
  loop, over a new lens `tmplAt_labels`) and `LazyErrorNodeSelector.Match` (over D2's body
  hypothesis: the terms' loop, parse errors appended, `NewAggregate`/`Flatten` at the boundary;
  lens `node_labelsField`). `extractNodeFields`' spec now takes the node's value `v` (`n ↦{dq} v ∗
  Node.own v dq d` in place of `nodeAt`), so that its caller keeps the labels map it read.
- **D2's body hypotheses regenerated at `edcadb1e5`** (the 15 `Spec/**/*_body.lean`): each
  `X.body` is again byte for byte the pinned Goose's `X.impl` without `pkgRef`'s same-name
  substitution (the scratch translator, the three packages' D2 exclusions dropped from a copy of
  the configuration; nothing else in their translation differs). They had been the old pin's
  output, without result variables.
- **Specified only**: `GetPodFromTemplate`, `RealPodControl.CreatePods`,
  `CreatePodsWithGenerateName`, `DeletePod`; boundary callees (hypotheses, pending approval):
  `Toleration.ToleratesTaint`, `utilerrors.NewAggregate`/`Flatten`, `cache.ObjectToName`,
  `RealClock.Since`, `ControlleeExpectations.MarshalLog`, `meta.Accessor` on a
  `*ControlleeExpectations`; `validation.ValidatePodName`'s value (`podNameValidatorOk`, a
  premise until the closed theorem's `Init.lean`).
- Built at Perennial `24bef275e` (`lake build`, 10556 jobs) before the merge of `lean`.

## The informers, fifth round: the reflector's list-watch (2026-10-28, branch `k8s-daemonset-proof`)

Phase 4's fifth round (`notes/k8s-daemonset-plan.md`, phase 4, "fifth round"), under D51 (no new
axioms; a gap or an unapproved boundary callee is a named hypothesis, `?` in
`etc/link-lean-first-k8scache.txt`, so `section links_pending` of the cache's `Link.lean`).

- **The reflector's state** (`RefInf.lean`): `reflSt r γa γi n`, the reflector goroutine's fields
  (`reflOwn`: last synced version, "unavailable" flag; `reflMisc`: `paginatedResult`, the watch
  timeouts), the invariant's half of its last version `n`, and a past API state at least `n` (so a
  relist is at least it). The list-watcher's contract `lwOk` (the model's typed `List`/`Watch` of
  the informer's resource: a `List` of a state at least any the caller knew; `typedListAt` now
  says a list has no continue token, apimodel's proof layer only).
- **Proved** (Spec + Proof, linked): `Reflector.list` (the listing goroutine with its `recover`,
  the pager at `relistResourceVersion()` and the retry from `""` after an expired or too-large
  version, the wait on the context, `syncWith`'s `Replace` pushed through `infInv_pushReplaceAU`:
  the list's objects registered, the log's table at a version at least the reflector's last),
  `Reflector.watch` (the watch loop from the last version: every event through `watch_evStepOk`, a
  change the log's next, a bookmark quiet; backoff after a retriable error, return after any
  other), `handleWatch`, `watchWithResync` (the resync goroutine under a child context,
  Perennial's `WithCancel`; its error channel never sent on), `startResync`/`resyncChan` (resync
  period `0`, `Main`'s), `ListAndWatchWithContext` (watch-list off: from `reflSt n`, it returns at
  some version `k`, at `n` after a failed list, or with the context seen done: `lwPost`), the
  pager (`New`, `SimplePageFunc`, `ListPager.list`, `ListWithAlloc`), `isExpiredError`,
  `isWatchErrorRetriable`, `isUnsupportedTableListObject`, `NewRetryWithDeadline`,
  `retryWithDeadlineImpl.reset`/`ShouldRetry`. Context facts in `RefCtx.lean` (`stableCtx`: a
  context whose `Done` is a fixed channel, `ctxSeen` once a receive on it succeeded).
- **Named hypotheses** (`?`): gaps `handleAnyWatch` (D4, `notes/k8s-daemonset-goose.md`) and
  `retryWithDeadlineImpl.After` (Perennial's `time` lacks `Time.IsZero`,
  `notes/perennial-changes.md`); not proved this round, `isTooLargeResourceVersionError` (needs
  `APIStatus`'s assertion and method specs); **pending approval** (boundary callees), the
  `apierrors` predicates (`IsResourceExpired`, `IsGone`, `IsTooManyRequests`, `IsInternalError`),
  `meta.ListAccessor`/`ExtractListWithAlloc`/`LenList`, `Trace.Step`; outside client-go, names
  only: klog's `FromContext` (non-nil context), logr's `V`/`Info`, `utilnet.IsConnectionRefused`,
  `rand.Float64`, `wait.Group.Start` (`RealClock.After` proved since 2026-11-28). Premises (not axioms): `rvuTyOk`, `bmTyOk`
  (`*RealFIFO`'s method sets), `errIsOk` (until premise fixes 1, 2026-11-10, also `Float64ToInt64Semantics`, the watch timeout: deleted, it contradicted Perennial).
- **Trust base unchanged**: the new results use only existing axioms (`RealClock.Now`,
  `Duration.Seconds_ptr`, `trace.New`/`LogIfLong`, `fmt.Errorf`) and the two `reflect.Type'`
  instance `sorry`s of the fourth round (the `Reflector` struct); `etc/tcb-report.py --check`
  matches `etc/tcb-baseline.txt` (751 axioms, 11 sorries). `meta.List`/`meta.Type` are now
  translated interface types (`meta.toml` imports `metav1`), not axiomatized types.
  `#print axioms` in `Proof/k8s_io/client_go/tools/cache/Results.lean`.
- **`HasSynced` ⇒ the first list is in the store** (`InformerSync.lean`, `InformerHasSynced.lean`;
  proved, no axiom). The invariant `infRes` gains the first list's version `f` (ghost `γi.first`,
  persistent once set: `infFirst γi v`) and the pure `syncOk`: before the first list the FIFO is
  empty, nothing is popped, the reflector has no version; after it, the FIFO's
  `initialPopulationCount` is the position of the first relist's delta among the deltas not yet
  done (after the applied-not-done ones, `apN`), or the store is already at its version; once
  synced, the store's version is at least `v`. Every accessor re-proved (`sync_pop`, `sync_apply`,
  `sync_done`, `sync_push`, `sync_replace_first`). New accessors: `infInv_hasSyncedAU` (at
  `HasSynced`'s linearization point, `true` gives `infFirst γi v ∗ infRvLb γi v`),
  `infInv_readLbAU` (a later store read is the server's table at a version at least such a bound);
  `infInv_pushReplaceAU` now also gives the reflector `infFirst` at its first list (`firstIf`).
  Linked: `RealFIFO_HasSynced_inf` (`Results.lean`). Not yet threaded: the first list's version
  against the state `Main` knew when it started the informer (the reflector's `list` gets a state
  at least it; `lwPost` does not carry `infFirst` out), and the informer's own `HasSynced` chain
  (`sharedIndexInformer` → `controller` → the FIFO, and C2's forwards).
  An observation, not reachable from the reflector: Go's `Pop`/`PopBatch` lower the count for a
  delta popped before the first `Replace` (a bookmark, which does not populate the queue) when its
  processing ends after that `Replace`, so a FIFO fed a bookmark first could report synced before
  the relist is processed; `syncOk`'s "empty before the first list" is what excludes it (the
  reflector lists first).
- **Not done this round**: `RunWithContext` (needs `wait`'s backoff `Until` and the watch error
  handler as hypotheses), the handlers' order against the chain (the handler history `γe` is not
  yet tied to the applied deltas), and the construction and `Run` of `Main`'s four informers
  (blocked on D2/C2).

## The informers, fourth round: the batch path, the reflector, the contract (2026-10-27, branch `k8s-daemonset-proof`)

Phase 4's fourth round (`notes/k8s-daemonset-plan.md`, phase 4, "fourth round"), under D51: `Main`
keeps `InOrderInformersBatchProcess` on, so the informers take the batch path.

- **The batch path, over two named hypotheses** (`BatchDefs.lean`; `?` in
  `etc/link-lean-first-k8scache.txt`, so `section links_pending` of `Link.lean`):
  `threadSafeMap.Transaction` (gap C4: the store after `St.txn`, each key's last write, the
  resource version the last object's when it has one) and `RealFIFO.PopBatch` (gap D3: the batch
  `FQ.batch`, `Pop`'s two linearization points, the deferred `FQ.popDoneN`, a lone delta by the
  single processing function). Both stated as what the code does (read 2026-10-27; reviewed by a
  fresh agent against the Go: no soundness problem; its one finding, that `popDoneN`'s `Nat`
  count cannot follow Go's `initialPopulationCount` below zero, is now a premise the caller shows
  at the deferred step, true of the informer's queue). **Proved over them**: `cache.Transaction`,
  `processDeltasInBatch` (the loop's writes `batchTxs`, the callbacks as closures over their
  iteration's `old`/`obj` made read-only, `inBatch`, one `Transaction`, the callbacks in order:
  `batchStep`), the shared informer's `handleBatchDeltas`, and `controller.processLoop` on **both**
  paths (the gate now returns any boolean, `gateOk`; the single-delta proof kept, the processing's
  contracts one family over batches). New method-set premise `batchTyOk` (`methodSet` is
  uninterpreted: `*threadSafeMap`, `*cache`, `*RealFIFO` implement the batch interfaces).
- **The store writer's allowed steps** (`InformerDefs.lean`): `storeWriter γ SW Rw` now admits only
  the steps `Rw σ σ'` (reads, and the delta's own store step `storeStepFD`/`batchStore`, both
  idempotent); every processing spec takes `⌜Rw σ σ ∧ Rw σ (step)⌝`. Why: the informer contract
  keeps the store's state in an invariant its readers (the listers) open, which cannot admit an
  arbitrary write; the old `storeWriter` (any `σ'`) made that impossible. Re-proved: `processDeltas`,
  `processReplacedAllInfo`, `reconcileReplacement`, `handleDeltas`, the batch path.
- **The reflector, first functions** (`RefDefs.lean`: the last synced version and the "unavailable"
  flag, owned by the reflector's goroutine, the only one that reads them in `Main`):
  `LastSyncResourceVersion`, `setLastSyncResourceVersion`, `setIsLastSyncResourceVersionUnavailable`,
  `relistResourceVersion` (`relistRV`), `rewatchResourceVersion`, `syncWith` (logically atomic at the
  FIFO's `Replace`).
- **Trust base**: new boundary axiom `errors.Join.wp_proof` (Go's "Join returns nil if every value
  is nil"); the two named hypotheses are not axioms but hypotheses of the results that reach them.
  **Two new `sorry`s** reached by the reflector's proofs: `reflect.Type'`'s generated instances
  (`Type'_typed_pointsto`, `Type'_into_val_typed`): `reflect` is names-only in Perennial and the
  `Reflector` struct has a `reflect.Type` field, so its instances rest on them
  (`notes/perennial-changes.md`, "`reflect.Type` in a struct field"). Baselines updated deliberately
  (`etc/tcb-baseline.txt`, `clientgo-cache`, `clientgo-informers`). (Both gone 2026-11-20, group `reflecttype`:
  Perennial `090fdac23` translates the interface type `reflect.Type`.)
- **The informer contract, started** (`InformerContract.lean`, `InformerRel.lean`,
  `InformerInv.lean`, `InformerGlue.lean`; all proved, no axiom, no `sorry`, checked with
  `#print axioms`). The model: an informer's state `InfP` (the store's view, the popped deltas, the
  queue, the reflector's last version) is **a chain over the server's log** (`InfP.ok`, from
  `InformerModel.lean`): the store is the log's table at its version, each queued delta is the next
  change after the previous version, a bookmark with no change between, or a relist at a version at
  least the last; so versions never decrease (`apply_rv_le`) and the store is the API state at its
  version (`ok_store`). The invariant `infInv γa r γf γt γi` (one per informer, namespace `infN`)
  ties it to the Go state: a past API state `σp` (`pastSt`), a registry of the Go objects handed to
  the FIFO with their model objects (ghost map, each object read-only: `objAt … discard`, deep
  persistence for every API type, `Proof/k8s_io/api/DeepBase.lean` and the generator
  `etc/gen-k8s-deep.py`), the FIFO's and the store's client halves, the processing goroutine's
  popped batch, the reflector's last version, a monotone lower bound on the store's version (what a
  lister reader keeps), and the pure relations (`fdRel`, `storeRel`, `poppedRel`, `fqOk`, keys
  good). **Accessors proved through it**: a lister read (`infInv_readAU`: the store's items are the
  log's table at a version at least every earlier read's), `PopBatch`/`Pop` and the deferred step
  (`infInv_popBatchAU`, `infInv_doneBatchAU`), the store writers of a batch and of one delta with
  their allowed steps (`infInv_batchWriter`, `infInv_singleWriter`, `…Finish`), registering an
  object (`infInv_register`), and the reflector's three pushes, each from **any** past state the
  reflector saw (ordered with the invariant's by `pastSt_cmp`): a watch change that is the log's
  next after its last version (`infInv_pushChangeAU`), a quiet bookmark (`infInv_pushBookmarkAU`),
  a relist's `Replace` of the log's table at the list's version, at least its last
  (`infInv_pushReplaceAU`). Phase D uses `infInv` and these accessors as the informers' contract.
- **A change to the apimodel's proof layer** (not its Go): `pastSt` now carries `histOk` of its
  history (`Defs.lean`), so two past states are ordered (`HistLemmas.lean`: `pairwise_cmp`,
  `pastSt_cmp`); `pastSt_of_auth` re-proved, every apimodel and dsmain proof re-checked.
- **Not done in this round**: the reflector's `list` (pager, the goroutine with `recover`, boundary
  axioms needed for `meta.ListAccessor`, `ExtractListWithAlloc`, `LenList`, `Trace.Step` and the
  `apierrors` predicates), `watch`, `ListAndWatchWithContext`, `watchWithResync`/`startResync`;
  `handleAnyWatch`'s hypothesis spec (D4) not yet written; the informer's construction and
  `RunWithContext`; the `HasSynced` part of the contract (synced only after the first relist is in
  the store: needs the first `Replace`'s position against `initCount` in the invariant); the
  handlers' part (each handler sees the store's changes in order: relating the notification history
  `γe` to the chain); typed informers (D2/C2).

## The informers, third round: listeners, processor, selectors (2026-10-27, branch `k8s-daemonset-proof`)

Phase 4's third round, continued (`notes/k8s-daemonset-plan.md`, phase 4, "third round").

- **The shared informer's notification path** (`shared_informer.go`). `processorListener.add`
  (send on `addCh`), `pop` (the select loop over `addCh`/`nextCh` with the `RingGrowing` buffer;
  closes `nextCh` when `addCh` closes) and `run` (the handler calls in order; `Finished` on the
  sync tracker for the initial adds; closes `runFinished`) are proved over `ListenerDefs.lean`'s
  `isListener` (two SPSC channel protocols, the buffer's length counter, the handler's contract
  `lhOk`). `sharedProcessor.distribute` is proved (read lock, `listeners` range) over `ProcDefs.lean`'s
  `isProc`/`procSend` (all listeners registered before the processor starts, as `Main` does); the
  sharedIndexInformer's `OnAdd`/`OnUpdate`/`OnDelete` are proved (`SIIDefs.lean`: `infH`, every
  notification recorded in a mono-list history `γe`), and `InformerHandler.lean` discharges
  `processDeltas`' `handlerOk` with them (`sharedIndexInformer_handlerOk`, in `Results.lean`).
  `synctrack.SingleFileTracker`'s `Start`/`Finished` are proved (`synctrack/Defs.lean`).
- **Pending hypotheses** (specified, `?` in `etc/link-lean-first-k8scache.txt`): `k8s.io/utils/
  buffer`'s `TypedRingGrowing.ReadOne`/`WriteOne` (`Spec/k8s_io/utils/buffer/`).
- **New `sorry`**: `ListenerDefs.lean`'s `deferred_HandleCrashWithLogger` (gap G-defer-variadic,
  `notes/perennial-changes.md`: the translation's deferred variadic call is a partial application
  that never runs; stated once, used by `pop` and `run`).
- **Premises**: receipt bounds (`receiptBound GF ≤ 2^63` for `add`/`Start`, `≤ 2^61` for `pop`'s
  ring) and the processor's `syncing = true` for every listener (`procP`; sound for `Main`: resync
  period 0).
- **Translation change**: `Code/k8s_io/apimachinery/pkg/util/wait.toml` imports `sync`
  (`wait.Group`'s fields were axiomatized, reaching `sorry` instances from `sharedProcessor`).
- **Label selectors and the DaemonSet lister's expansion.** A selector model (`meta/v1/SelDefs.lean`:
  requirements, `selMatch`, `selValid` over the uninterpreted `axiom reqsValid`), a new
  trust-boundary axiom `labels.LabelSelectorAsSelector.wp_proof` (an error iff the selector is
  invalid; otherwise a `Selector` whose `Empty`/`Matches` follow the model), and a strengthened
  `labels.Everything` axiom (a non-nil selector: `Empty()` is `true`, `labels.MatchesNothing` returns `false`). Proved from them:
  `daemonSetLister.GetPodDaemonSets` and `GetHistoryDaemonSets` (logically atomic: one read of the
  store; the DaemonSets of the object's namespace with a valid non-empty selector matching its
  labels, in list order; errors on no labels or none found), `fmt.Errorf` over string/map
  arguments from Perennial's model (`ErrorfLabels.lean`). Linked in `--k8sinformers`.
- **Trust base**: global and both client-go collections gain `deferred_HandleCrashWithLogger`
  (`sorry`); the informers collection `reqsValid`, `LabelSelectorAsSelector.wp_proof`,
  `labels.Everything.wp_proof` (baselines updated deliberately). No client-go bug found.
- **Not done**: the ring buffer's proofs; `NewSingleFileTracker`, per-handler `HasSynced`;
  `AddEventHandlerWithOptions`/`addListener`/`sharedProcessor.run`/`shutdown` (closing `addCh`
  needs a permit shared through `listenersLock`/`startedLock`; `RunWithContext` sets `stopped`
  before stopping the processor, so no send on a closed channel); the reflector (item 4); the
  informer contract's assembly (item 5).

## The informers, third round: index values per item (2026-10-27, branch `k8s-daemonset-proof`)

Phase 4's third round (`notes/k8s-daemonset-plan.md`, phase 4, "third round"). **Index values per
item** (the approved design change): an index function's contract is now a relation between an
object and its values (`StoreDefs.lean`'s `Fn GF := GoInterface → List GoString → IProp GF`,
functional, `fnFun`), no longer a pure function of the interface value (which cannot describe a
heap-allocated object's fields). The store's lock invariant records each item's values per indexer
(`StoreModel.lean`'s `IV`, `tsP`'s `iv`, `itemsIv`), exact for the indices (`ixOk`) and none for
absent or `nil` items or non-indexers (`ivWf`); the abstract state `St` and every writer's spec are
unchanged. The index queries return the relation's facts: `ByIndex`/`Index` (and
`ListAllByNamespace`'s `nsKeys`, the listers' `List`) give `idxSel F items S ks`: the keys whose
recorded values meet `S`, with `F o vs` for each item (so a client whose relation reads the
namespace learns each returned object's namespace); `Index` also the query object's values `vq`.
Re-proved: `updateSingleIndex`, `updateIndices` (now: the key's new values `vs`, the old ones under
other names), `updateLocked`/`deleteLocked` (now return the whole invariant), `Update`,
`DeleteWithObject`, `Replace`, `AddIndexers` (the re-indexing loop over recorded values),
`ByIndex`, `Index`, `getKeysFromIndex`, `NewThreadSafeStore`, `ListAllByNamespace`, the listers. No
axiom or `sorry` added (`etc/tcb-report.py --check` and both client-go collections unchanged).

## The informers' processing, indexers and listers proved (2026-10-27, branch `k8s-daemonset-proof`)

Phase 4's second round (`notes/k8s-daemonset-plan.md`, phase 4, "proofs, second round"), no
`sorry` added: the store's keys and resource versions per call (refactor); `AddIndexers`,
`GetIndexers` (with sets' `KeySet`, `List`, `HasAny`, `Intersection`, `UnsortedList`, `New`);
`processDeltas`, `processReplacedAllInfo`, `reconcileReplacement`,
`sharedIndexInformer.handleDeltas` (handler contract a premise); `controller.processLoop` on the
single-delta path (premise: the batch gate off; `Main`'s default takes the batch path, D3/C4 open);
`ListAll`, `ListAllByNamespace`, the generic and the four typed listers `Main` uses (new link mode
`--k8sinformers`, `Proof/k8s_io/client_go/informers/Link.lean`). New trust base: boundary axioms
`apps/v1.Resource`, `core/v1.Resource` (names-only; returns some `GroupResource`);
`schema.GroupResource.String` reused; meta/v1's `NamespaceAll` now translated. Bug filed:
`issues/k8s-clientgo-getindexers-unlocked-map.md` (`GetIndexers` reads the indexer map unlocked,
racing `AddIndexers`). Not done: the reflector, the processor and listeners, the factory, the
informer contract's assembly, `GetPodDaemonSets`/`GetHistoryDaemonSets`.

## The informers' store and FIFO proved (2026-10-27, branch `k8s-daemonset-proof`)

Phase 4's proofs so far (`notes/k8s-daemonset-plan.md`, phase 4's status "proofs"): linked in
`Proof/k8s_io/client_go/tools/cache/Link.lean`, results in `Results.lean`, TCB collection
`etc/tcb-collections/clientgo-informers.txt`; no `sorry`. The pure informer contract
(`InformerModel.lean`: the store is the log's table at its version, versions monotone across
relists, `HasSynced` after the first `Replace` is processed). `store.go`'s `cache` over the
thread-safe store (every method the informer and listers call, `Index`,
`LastStoreSyncResourceVersion` under the `AtomicFIFO` gate). `RealFIFO` (atomic events):
producers logically atomic over the queue's state `fifoSt γ q` (`FIFODefs.lean`), `Pop` with two
linearization points around the processing (the lock released meanwhile when
`unlockWhileProcessing`). New trust base: `tools/cache`'s package fact (`ErrFIFOClosed_init`,
`errorStopRequested_init`), boundary axioms `trace.New`, `Trace.LogIfLong`,
`GroupVersionResource.Empty` (`notes/k8s-daemonset-goose.md`, "What the informer proofs added").
Not done: the reflector, controller loop, shared informer/processor/listeners, listers, factory;
the batch path (D3/C4) that `Main`'s default gates select. No client-go bug found.

## The informers translated (2026-10-27, branch `k8s-daemonset-proof`)

Phase 4's first step (`notes/k8s-daemonset-plan.md`, phase 4's status;
`notes/k8s-daemonset-goose.md`, "The informers"): client-go's informer layer with bodies in project
`k8s-apiserver`: all of `tools/cache` (the reflector, `RealFIFO`, `DeltaFIFO`, the controller, the
shared informer, its processor and listeners, `ListWatch`) but the gaps' functions, `tools/pager`,
`tools/cache/synctrack`, `k8s.io/utils/buffer`, the factory (`NewSharedInformerFactory`, `Start`,
`InformerFor`, `Apps`, `Core`), `informers/{apps,core}{,/v1}`. Of the 312 informer functions `Main`
reaches, 288 have bodies. New gaps: **D3** (C4's `min` on `time.Duration`, in `RealFIFO.PopBatch`,
the batch path `InOrderInformersBatchProcess`, on by default, selects; with `Transaction`, C4 too,
it blocks the store's write path under `Main`'s gates), **D4** (a labeled `break`:
`handleAnyWatch`, the reflector's watch loop), D5 (anonymous-struct package variables, unreached);
C2 again (the typed informers' promoted methods: every call the controller makes on an informer),
D2 again (the typed informers' list-watch closures), C6 worked around. Package-init instances for
the new imports in the watch cache's `Base.lean` (`rest`'s moved there from `apimodel/Base.lean`);
`etc/gen-init.py` regenerated (11 new `Init.lean`s).

## The DaemonSet controller: pin, `Main`, translation (2026-10-27, branch `k8s-daemonset-proof`)

Phase 0's program and phase 1's controller half (`notes/k8s-daemonset-plan.md`;
`notes/k8s-daemonset-goose.md`). `examples/k8s/daemonset/go.mod` requires `k8s.io/kubernetes` at
master `878cfa6c4cc7` (2026-10-21) with its staging modules replaced by their mirrors (the shared
pins; component-base, component-helpers, controller-manager, kubelet, apiextensions-apiserver,
ktesting at their latest commit by 2026-10-21T22:14Z; `CLIENT_GO_PINS` checks the shared ones).
`dsmain.Main(checks)` is the theorem's program (feature gates set with `SetFromMap`; the model with
every failure but `AmbiguousWrites`; the real informers and controller; a checker panicking on two
pods of the DaemonSet bound to one node); its `-race` tests never panic (300 runs of `Main(2000)`, no panic; the checker catches the known bug in 4 of 100 runs with `AmbiguousWrites`) (before D51; since D51 `Main` runs with `AmbiguousWrites` and the checker panics in about 2 of 100 runs: expected while the bug is unfixed). Translated
(project `k8s-daemonset`): the controller's closure with bodies, 248 of 265 functions; gaps D1
(range over a function, unreached) and **D2** (G3's same-named-package substitution: `syncDaemonSet`,
`createPods`, `DeletePod`, `ComputeHash`, the node-affinity matchers names only; blocks the S1 proof
until the Goose fix, tried in a scratch translator). The call graph of `Main` is the worklist for
phases 4-6 (`etc/k8s-worklist.py`: 1020 functions, 623 in the verified layers, 397 at the
boundary). No new axiom or `sorry`; no existing translation changed.

## The model API server specified and proved (2026-10-27, branch `k8s-daemonset-proof`)

Phase 3 of the DaemonSet plan (`notes/k8s-daemonset-plan.md`, phase 3's status;
`notes/k8s-apimodel-goose.md`). `examples/k8s/daemonset/apimodel` translated (project
`k8s-daemonset`), specified (`Spec/.../k8sdaemonset/apimodel/`) and linked (`etc/gen-link.py
--apimodel`; `Results.lean`; TCB `etc/tcb-collections/k8s-apimodel.txt`). The model stays the
trust base (D50's last paragraph): these specs are an internal layer. The server's operations are
logically atomic over `apiState γ σ` (a history of `St`: versions, UIDs, per-resource objects and
change log, `St.wf`); the failure premise is configuration (`mayHappen flag admin`). Proved:
`NewServer`, `create`, `get`, `list`, `update`, `remove`, `watch` (over the goroutine `run`'s spec),
`Stop`, `ResultChan`, the typed clients and clientsets. Pending (hypotheses): `watcher.run`,
`preparePod`, `prepareDaemonSet`, `updateDaemonSetStatus`, `daemonSetStatusEqual`; `copyObject` a
`sorry` (C8). No infidelity found in the model.

## client-go's thread-safe store verified (2026-10-27, branch `k8s-leaf-cache`)

Phase 2 of the DaemonSet plan, `tools/cache`'s local store (`notes/k8s-daemonset-plan.md`, phase 2's
status): `etc/gen-link.py --k8scache` links `Proof/k8s_io/client_go/tools/cache/`; results in
`Results.lean`, TCB `etc/tcb-collections/clientgo-cache.txt` (axiom `strconv.ParseInt` only, no
`sorry`). `threadSafeMap`'s readers and writers are logically atomic (`@@ ∅`) over `storeSt γ σ`
(items, `rv`, indexers), the lock's resource `tsP` (`TSDefs.lean`) holding the fields, the indices
(`ownIx`, nested maps of sets) exact for the items (`ixOk`), and a ghost mirror of the layout.
`rv` is the last write's, not monotone. Fresh review: no unsound premise; `DeleteWithObject`'s
object given its own contract (tombstones). The `cache` wrapper, `Index`, `AddIndexers`,
`Transaction` remain.

## client-go's consistency store verified (2026-10-27, branch `k8s-leaf-cache`)

Phase 2 of the DaemonSet plan, its `util/consistency` part (`notes/k8s-daemonset-plan.md`, phase 2's
status): `etc/gen-link.py --consistency` links `Proof/k8s_io/client_go/util/consistency/` (with
apimachinery's `resourceversion`) in its `Link.lean`; results in `Results.lean`, TCB
`etc/tcb-collections/clientgo-consistency.txt`. Every translated function of the package is proved,
no `sorry`. `WroteAt`, `Clear` and `EnsureReady` are logically atomic (`<<{ … }>>`, AtomicFupd)
over the abstract state `consState γ M` (`M`: owner to UID and newest version per group resource;
`Model.lean`), linearizable although `WroteAt` writes the record after finding it and
`EnsureReady` clears it in a second critical section: the invariant (`Defs.lean`, `consInv`) tracks
pending writes (the abstract versions are the newest of the physical and pending ones,
`absVsOk`) and `EnsureReady`'s slot (it deposits its permission, and deletes the record abstractly
when the check passes). The documented precondition ("Must not be called concurrently with WroteAt
for the same owner") is a resource: the store is built for caller-chosen fractional permissions
`T o q` (`WroteAt` needs some `T o q`, `EnsureReady` `T o 1`, `tokExcl T`). `EnsureReady` returns
`nil` only with `readyRec`: per recorded version, a registered store returned a non-empty `readRV`
with the caller's contract `G` and, if `readRV` is well formed, at least the recorded one (the
fail-open on a malformed `readRV`, `"0"`, stated; judged unreachable over kube-apiserver,
`nonissues/k8s-consistency-malformed-rv-ready.md`). `LastSyncRVGetter` is an abstract
contract (`getterOk`). Trust boundary: `resourceversion.isWellFormed` (gap C1) and
`schema.GroupResource.String` (names only), both axioms; `CompareResourceVersion` proved as the
comparison of decimal values (`lexCmp_eq_cmpNat`). Callers need one of the map lock's reader slots
per concurrent `WroteAt`/`EnsureReady` (`consReader`, `NewConsistencyStore` hands out all).
Tooling note: `wp_apply` misbehaves after an atomic spec applied with `iapply`
(`notes/perennial-changes.md`).

## client-go's work queue verified (2026-10-27, branch `k8s-leaf-workqueue`)

Phase 2 of the DaemonSet plan, its `util/workqueue` part (`notes/k8s-daemonset-plan.md`, phase 2's
status): `etc/gen-link.py --workqueue` links `Proof/k8s_io/client_go/util/workqueue/` (with
apimachinery's `sets.Set`'s `Has`/`Insert`/`Delete`/`Len`) in its `Link.lean`; results in
`Results.lean`, TCB `etc/tcb-collections/clientgo-workqueue.txt`. The typed queue (`Get` hands out
an exclusive per-key token that `Done` takes back), the rate limiters, the delaying queue's heap,
`insert`, waiting loop and constructors, the rate-limiting queue's own methods and constructor.
Not linked: gap C2's 14 promoted methods, `?` in `etc/link-lean-first-workqueue.txt` (their specs
hypotheses of the results reaching them, `notes/k8s-clientgo-goose.md`); the waiting loop's
deferred `HandleCrashWithLogger` (`sorry`: Goose drops a deferred call's variadic argument,
`notes/perennial-changes.md`). New trust boundary (axioms, names-only callees): `k8s.io/utils/clock`'s
`RealClock`/`realTimer`/`realTicker` methods, `klog.Background`,
`utilruntime.HandleCrashWithLogger`, `rate.Limiter.Reserve`, `rate.Reservation.Delay`,
`heap.Init`, `heap.Pop`, `math.Pow`, `time.Duration.Nanoseconds` (through a pointer); new semantic
premises (`SEM_PREMISES`): `MutexLitSemantics` (`&sync.Mutex{}`), `UntypedIntToFloat64Semantics`
(`float64(math.MaxInt64)`). The package fact: the global metrics provider is the no-op one
(`SetProvider` never called). Issues: `k8s-workqueue-done-without-get-duplicates`,
`k8s-workqueue-exponential-backoff-2to63`.

## client-go's leaf libraries translated (2026-10-26, branch `k8s-clientgo-leaf`)

Phase 1 of the DaemonSet plan, its leaf-library half (`notes/k8s-clientgo-goose.md`, D49): in
project `k8s-apiserver` of `etc/goose.py`, with bodies `util/workqueue`, `util/consistency`,
`util/flowcontrol`, `util/retry`, `features` (its initialization names only), `tools/cache`'s local
half (store, thread-safe map, indexers, keys, listers' helpers, `WaitForNamedCacheSyncWithContext`;
an explicit `translate` list, which sidesteps the `comparable` blocker), the listers
(`listers`, DaemonSet, ControllerRevision, Node and Pod listers), apimachinery's `util/sets`,
`util/resourceversion` and `wait.ExponentialBackoff`; types only `k8s.io/api/{apps,core}/v1` (all
361 types concrete), `api/resource`, `util/intstr`, `util/naming`, `util/version`,
`k8s.io/utils/trace`, `github.com/go-logr/logr`. Gaps C1-C7 (Perennial entries for C1-C5); C2 blocks the
queue's proofs through its interface until a Goose fix (one line, tried locally) and a pin bump.
Package initialization: `etc/gen-init.py`'s `ROOTS` gain workqueue, consistency, retry and the two
listers packages (`SPECIAL` entries for cache, workqueue, retry: composite-literal initializers);
the instances in `Proof/k8s_io/client_go/Base.lean` (and, for what `tools/cache` and klog import now,
the watch cache's and etcd3's `Base.lean`). No specs or proofs. Trust base: one new axiom,
`logr.opaqueInitsOk` (k8setcd3's init chain; baseline and its collection updated).

## A durable kv example and the durable-state extension (2026-10-27, branch `worktree-durable-kv`)

Nothing proved (the raft proof is being refactored); the code, its GooseLang extension and its
translation are in place for proofs later.

- **`examples/lib/durable`**: a node's durable state, named files read and written whole
  (`Read(name) (string, bool)`, `Write(name, data)`): the operating system's file API only
  (`os.ReadFile`; a temporary file, synced, renamed over the file, the directory synced), the
  operations serialized and retried until they succeed. Its functions are `trusted`
  (`Code/github_com/mit_pdos/etcd_grove/examples/lib/durable.toml`), modeled by
  `TrustedCode/github_com/mit_pdos/etcd_grove/examples/lib/durable.lean`.
- **The extension `durableExt`** (`GooseLang/Ext/Durable/Impl.lean`, trusted: the operations
  `"Read"`/`"Write"` on a map from names to contents, absent files included; files survive a
  crash) and `Specs.lean` (proved, no `sorry`): the ghost state is one ghost variable of all
  the files (`durableOwn fs`, so a spec can say a file is absent), `wp_DurableRead`,
  `wp_DurableWrite` and their logically atomic forms, and a closed program proving
  `HasExt durableExt` by `rfl`. The proof prelude `Proof/DurablePrelude` (lakefile glob
  `GooseLang.+`). No crash adequacy instance yet (Perennial's `fsExt` has one,
  `Perennial/GooseLang/Ext/Fs/Adequacy.lean`).
- **`examples/raft/kvfile`**: kv (Put, Get, Append through the log) with each replica's raft
  state -- hard state, log, latest snapshot (which holds the store and the answers of the
  operations applied) -- in one file, rewritten whole before a Ready's messages are sent and
  after each snapshot and compaction (every 100 entries); a replica restarts from its file
  (`raft.RestartNode`, `Applied` at the snapshot) and replays its log. Clients (`Cluster`) give
  operations unique encodings (an epoch kept durably in `dir/epoch`, a sequence number) and
  propose one again, with the same encoding, after a crash or a timeout; a repeat is answered
  with the recorded answer. Tests (`go test ./durablekv`, race-clean): porcupine with random
  replicas crashing and restarting, the whole cluster stopped and restarted past several
  snapshots, the storage's encoding round trip; `cmd/durablekv` runs the check and `put`/`get`
  across processes. Porcupine's search, not the store, keeps the check to about 8 clients.
- **Translation**: projects `durable` and `durablekv` of `etc/goose.py`; goose needs to know
  nothing of the extension (the trusted model names it). The pin `25bd32450` (Perennial's
  extensions named in the syntax: `notes/perennial-changes.md`, "GooseLang: extensions outside
  Perennial, named in the syntax", landed) has the Perennial side; the bump from `edcadb1e5`
  changed no translation but `durablekv`'s.

## kvreconf's snapshot goroutine (2026-10-30, branch `repair`)

kvreconf's snapshots and compaction are in a goroutine of their own per replica (`snapshotter`; `run`
sends it requests on a capacity-1 channel without waiting), as etcd's apply thread does beside the
raft goroutine (`notes/decisions.md`, "kvreconf's snapshots in a goroutine of their own").
`MemoryStorage`'s specs are the two-writer ones the server's repair will reuse: the persistent
`memSnapLb γs i` in place of the exclusive `memSnapExact` (`CreateSnapshot` either way, `Compact`,
`ApplySnapshot`), `NewMemoryStorage`'s exclusive `memSnapNone` (opened by `memSnapNone_open`), and
`Snapshot`'s `b = true` form answering exactly the empty snapshot while `memSnapNone` is held (R1).
The deviations and the server's note: `notes/raft-unified-plan.md`, "Spec changes during U8 v2",
the kvreconf-snapshot-thread entry. Raft's MemoryStorage proofs and kvreconf's (`request`,
`snapshot`, `snapshotter`, `run`, `stop`, `newReplica`; `maybeSnapshot`/`maybeCompact` removed)
re-proved, `raft_kvreconf_porcupine_safe` rebuilt with the same statement, no `sorry`, no new axiom.
A local Perennial-shaped lemma: `bag_nb_send_au` (`notes/perennial-changes.md`).

## `lean` merged into `repair` (2026-10-30, branch `repair`)

`origin/lean` (`08b447f059`, 335 commits since `7d85376bc3`) merged into `repair` (raft-final +
kvreconf-final): the Perennial pin `6b58510f9` -> `ad74ee4f6` (uniform function results), the
server's proofs, examples, k8s, RaftWitness, the `spec` skill (repair's 2026-10-29 lesson folded
into `.claude/skills/spec/`). Raft's tree kept repair's version, with lean's adaptations to the pin
ported (`wp_auto` before `wp_with_defer`, the result's `$r0` in place of `wp_alloc`); no content
conflict in raft or kvreconf. The raft pin stays `565c2bd` (a2), the etcd pin is lean's `249d76bea`.
Only kvreconf's translation changed on regeneration. kvreconf's proofs adapted the same way, and
`Run` to lintest's `applySpec` now passing a thread token (as lean's kv `Check`).

Built, no `sorry`: raft's `Link`/`Linked`/`Results`/`MemstorageApi`, `Spec...raft.v3.Api`, every
module of raft's tree, kvreconf's `Results` (`raft_kvreconf_porcupine_safe`). `etc/api-check.py
etc/api/raft.txt --check` and `etc/gen-interface.py etc/api/raft.txt --check --layout` pass
(interfaces unchanged); `etc/goose.py --check`, `etc/gen-init.py --check` pass.

Broken by raft's new API (the full `lake build`: 674 modules fail, all cascading from three causes):
- `Proof.go_etcd_io.raft.v3.MemstorageAU` is gone (the old storage contract): imported by
  `examples/raft/kv/{KV__run,Reconf}` and the server's `InvApplyAll`, `EtcdServer__compactRaftLog`.
- raft's committed log now also drops empty `ConfChangeV2` entries (`isEmptyV2`): the proofs about
  the filter fail in `examples/raft/kv/Base.lean:370` and the server's `SrvRaftLog.lean:205,304`.
- Through them: the server (etcdserver, v3rpc, ...), client/v3 and its users, and the examples on
  the server or kv (common, putget*, linkvtxn, linkv3p, authkv, watchkv, cachekv, k8setcd3), k8s's
  apiserver storage. RaftWitness, durable/durablekv, porcupine, lintest build.

## Porcupine PR #46: the DAG search, in the part `PorcupineDag/` (2026-11-02)

porcupine's open pull request #46 (`practical-systems-iitd/porcupine` `29a6b8e6c`), vendored beside
v1.3.1 in `third_party/porcupine-dag/` and translated into the part `PorcupineDag/` (project
`porcupine-dag`; its `Init.lean` and `Closures.lean` generated by `etc/gen-init.py`'s part mode;
`Link.lean` by `etc/gen-link.py --porcupine-dag`). Every translated function on the
`CheckOperations*` path is proved and linked: `wp_CheckOperations`, `wp_CheckOperationsTimeout`,
`wp_CheckOperationsVerbose` rest on no `sorry` and no axiom of this repository (only Lean's and
Perennial's standard-library type axioms; `[NaInvG GF]` assumed as for v1.3.1). The specs:
`b = true ↔ LinearizableCO S.M (histOf ops) (clientOrder ops)` (the three outcomes for the
`CheckResult` ones) with `⌜HistOk ops⌝ ∗ ⌜ClientsOk ops⌝` in the precondition; `Results.lean`'s `spec_seq` gives v1.3.1's
`b = true ↔ Linearizable …` under sequential clients and `spec_sound` gives `true → Linearizable`.
Trust base: `etc/tcb-collections/porcupine-dag.txt` (12 roots, no axiom of this repository, no
`sorry`; baseline 2026-11-03). Merged into `lean` 2026-11-03. Plans, reviews, checks,
amendment: `notes/porcupine-dag-plan.md`; design:
`notes/decisions.md`, "Porcupine PR #46".

## `examples/raft/kvreconf`'s proof: `raft_kvreconf_porcupine_safe`, no sorry (2026-10-30, branch `kvreconf-final`)

`raft_kvreconf_porcupine_safe` (`Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvreconf/Results.lean`):
every execution of `initialize'(); Main()` of fewer than `2^63` steps has no stuck thread and no
panic, so porcupine accepts the store's trace (`Main` panics otherwise). On `raft-final` 9491b601ab
(raft's Link with no `sorry`). `#print axioms raft_kvreconf_porcupine_safe`: no `sorryAx`, no kvreconf
axiom; Lean's three, raft's `ccDecodeV2_nil`, `initLb_of_spec`, the trust-boundary specs it rests on
(`DescribeConfChange`, `context.ErrAny`, `fmt.Errorf`, `ConfChangeType.String`, protobuf's
`proto.{CloneConfState,CloneEntry,CloneSnapshot,EqualConfState,MarshalConfChange,
MarshalConfChangeV2,SizeEntry,UnmarshalConfChange,UnmarshalConfChangeV2}`, Perennial's `time.Now`,
`Timer.Stop`) and the usual axiomatized types. Trusted Goose models newly in its base: gokv's
`trusted_proph` (`NewProph`, `ResolveBytes`) and primitive's `NewProph` (the atomic `Read`'s
prophecy). `etc/tcb-report.py --roots kvreconf` not run (it needs the whole repository built; the
clients are repaired later).

Every function on `Main`'s call graph has its spec and proof (Spec/Proof pairs under
`…/examples/kvreconf/`; `Link.lean` by `etc/gen-link.py --kvreconf`). `Cluster.Read` is logically
atomic (`Cluster.Get.spec` word for word, user-approved 2026-10-30), by a prophecy of its answer.
Go changes, each in `notes/decisions.md` ("kvreconf-final"): `validConf` below `2^61` ids, `copyMsg`
instead of `proto.Clone` of a message, `step` drops on any error, `Read`'s prophecy. Raft API gaps
found and fixed on raft's side: `Membership.Valid.snapListsOk'`, `readyRest_indices`,
`ownSnapM_combine` importable. Perennial: `wp_Mutex_Lock_fresh` (`MutexFresh.lean`) and
`ResolveBytes.spec` are local, proved, proposed in `notes/perennial-changes.md`. `examples/raft/kv`'s
`KV.Read` keeps the lower-bound spec (kv's porcupine traffic issues no reads). Structure: the plan's
"kvreconf-final" section.

## `examples/raft/kvreconf`'s proof, track C: the leaf layer (2026-10-29, branch `raft-unified-kvreconf`)

Track C of the parallel raft-unified effort (`notes/raft-unified-plan.md`, U11; "Track C log" there;
`notes/decisions.md`, "Track C: kvreconf").

- **Go** (minimal, recorded): `maxIndex`/`fits` (a `Ready` whose entries would take the log past
  `2^61` stops the loop, as kv's), `maxSeq` (no operation id or read sequence number reused: `do`
  hangs, `read` answers no-answer, at `2^64 - 1`), `within` without its early `return` (kv's form;
  the same answers). No change to any random choice. `go vet ./...` and the quick tests pass.
- **Translation**: Goose project `kvreconf` (`etc/goose.py`, packages `["."]`, kv's roots); the
  whole package translates (`Code/`, `GeneratedProof/`). Its initializer and package table
  (`etc/gen-init.py`: `ROOTS`, `PROGRAMS`), which adds raft's `confchange` and `tracker` to
  `PkgInitExt`'s `ExternalInit` (the generated list of initializers `initLb_of_spec` covers).
- **Proved** (no `sorry`, no axiom; `Proof/github_com/mit_pdos/etcd_grove/examples/raft/kvreconf/`): the
  pure model (`Base`: kv's, under `EtcdGrove.kvreconf`, with kvreconf's 17-byte encoding and no
  `Append`; `opsOf` now drops empty `ConfChangeV2`s), the porcupine model (`ModelDefs`), the store's
  conf-change rule (`Rule`: `kvrRule`, `ConfOk`); and the specs and proofs of `encode`, `decode`,
  `readCtx`, `decodeReadCtx`, `putBytes`, `getBytes`, `putMap`, `getMap`, `encodeState`,
  `decodeState`, `less`, `sortStrings`, `copyMap`, `within`, `hashString`, `hashMap`, `fits`,
  `oneIn`, `below`, `pick`, `Model`, `Gen`. `validConf.spec` stated (its proof waits for track B's
  `confchange`/`tracker` API).
- **Since** (the coordinator's answers): every replica starts by `RestartNode` on the bootstrap
  `ConfState` (no `StartNode`); `RaftAssume.lean`, the record of what kvreconf assumes of raft under
  the frozen names until tracks A/B prove it (`committed_confDecodes`, `applyChange_asV2`,
  `nodeLive`/`nodeStopped`, `Stop`, the stopped `ApplyConfChange`/`Advance`; more as the proofs need
  them); `ConfStep.lean` (proved): a replica's `confAt` past a normal entry and past a conf entry
  (the recorded decision, `confPolicy_decide` under `kvrConfN`).
- **The invariant** (`Defs.lean`, builds): the store's invariant as kv's, minting by the cluster's
  operation ids and per-replica read sequence numbers; a replica's lock holding its replicated state
  (map, applied table, `r.cs` with `confAt` at `r.index` or `nil` with `nodeStopped`, `r.index`), the
  waiters and reads; the snapshot registry (`kvrSnapRecOk`: committed prefix, `confAt`, `StateEnc`
  data); `kvrCluster`. Not yet: the cluster's lock invariant (replicas, `nextOp`, `nextID`,
  `joinAuth`), the run loop's own state, the storage's (waits for track B's hold mark).
- **Since** (2026-10-29, after merging track B's client confchange API): `validConf` and
  `Replica.applyOp` proved; `Defs` splits the replicated state between the applier (`repOwn`) and the
  lock (`repShared`). Next steps: the plan's Track C log, last entry.
- **Since** (2026-10-29, second agent): the conf entries' shape in the invariant (`ConfShaped`;
  `committed_confDecodes` left `RaftAssume`); the Go change `stop` waits for `run`/`ticker` before
  stopping the node (the applier never meets a stopped node: it holds `nodeLive`); proved `Stats.add`,
  `Replica.applyConf`, `Replica.applyEntry`, `Replica.answer`, `Replica.install`. Next: the plan's
  Track C log, last entry.
- **Not started**: the storage instance and the wrapper's methods, `maybeSnapshot`, `maybeCompact`,
  `run`, the replica's client methods, the cluster's functions, `Link.lean`, `raft_kvreconf_porcupine_safe`. Blocked on, or to be stated as
  hypotheses of, the raft specs the frozen design has and the API does not yet (decisions entry).


## raft-final: raft's final proof, no `sorry` (2026-10-30, branch `raft-final`)

The final raft proof, after `notes/raft-unified-plan.md`'s design (the coordinator's gap design and
its review, amendments A1-A10, K5 back in by the user's decision): one cluster with snapshots,
reconfiguration by client decisions and leader transfer. The statements were fixed in phase 1 and
reviewed; step 1 fixed them (F1-F5: `UniNames` in `isNode`/`sentMsg`, the API check passing,
`MemoryStorage.InitialState` importable, `StepGhostMode`/`dlvKeys` internal, `Propose`'s `propErrS`).
Phase 2 proved every `sorry` in eight file-disjoint tracks; phase 3 linked the results. **Raft's
`Link`, `Linked`, `Results`, `Api` and `MemstorageApi` build with no `sorry` in raft's tree**, and no
linked result or API law depends on `sorryAx` (`Results.lean` prints the axioms of every linked
result and of the node API's and storage's laws). The only new axiom is `ccDecodeV2_nil` (approved by
the user); `etc/tcb-collections/raft.txt`'s baseline is not yet updated (`etc/tcb-report.py` needs the
whole repository built, and the clients are still broken). Spec changes, public and internal, are
logged in the plan's "Spec changes during raft-final". The public ones beyond phase 1: `readySnap
none`'s indices conjunct with `readyRest_indices`, `Membership.Valid.snapListsOk(')`,
`memStorFresh_compacted`, the snapshot combine lemmas in `InvPb`, and `Linked` exporting every node
method and the rest of `MemoryStorage`. Clients (kv, the server, the other examples) stay broken until
the repair phase; kvreconf (branch `raft-unified-kvreconf`) builds on this. Debt: `NGhost.xw` is
visible through `Defs` (importable); the no-snapshot flag `NGhost.ns` and the static mode are still in
place; the overlapping `step_xw` lemmas (P4's, `LemmasP3bXw`).

## Raft unified, track A: U7 steps (i)-(ii), stopped (2026-10-29, branch `raft-unified`)

- `SentMsgShape` defined (`ApiVocab.lean`, no spec uses it yet); `raft.send`'s `SendOk` takes a
  term past `0` for every stamped type, threaded as premises through the leader-side senders and
  the follower handlers (raft-internal specs only). Stopped there on the coordinator's change of
  plan: the remaining invariants (U7's rest, U9) are to be designed as one reviewed design first.
  Changes and what the send path taught: `notes/raft-unified-plan.md`, "Spec changes during track A
  (third)".


## Raft unified, track A: `Campaign` and `Status` (2026-10-29, branch `raft-unified`)

- `node.Campaign.spec` and `node.Status.spec` over `isNode`, proved and linked (`node.wp_Campaign`,
  `node.wp_Status`). `Campaign`'s `MsgHup` goes through an internal disjunct of `netP` (`hupP`, a
  time receipt of `Campaign`'s own). `Status` gives the new sealed `statusOwn` (heap ownership only).
  Spec changes: `notes/raft-unified-plan.md`, "Spec changes during track A (fresh)". Still open in
  U7: `SentMsgShape` in every cluster, the re-forwarded transfer request, `TransferLeadership` over
  `isNode`, and the read-credit exchange (the hand-off there, item 3).

## Raft unified, U8 v2: the storage contract as range ownership (2026-10-29, branch `raft-unified-storage2`)

Candidate 17 rev 3 (`notes/spec-first-study/raft-storage-spec.md`) replaces the hold (`raft-unified-storage-wip`,
superseded). Steps 1-2 built: the range vocabulary (`StorageModel`: `storLog`/`storEnd`/`storCompacted`), the
parametric contract `isStorageP SV Bnd`, `snapshotValid`, raft's view `ownStorage sn st σ` with its read
triples derived from the contract (`InvStorageRead`) and its moves as lemmas (`InvStorageLaws`), `ownRaftLog`
over it, and every `raftLog.*`/`unstable.*`/`newLogWithSize` proof. Step 3a (the raft level) built: the contract's
third parameter `DL` (a stored snapshot's index at most what raft committed, `raftDL`/`DtOk`: `maybeSendSnapshot`'s
`SnapOk`), the snapshots' certificates as pins of raft's storage names (`svCert`, `ksnCert`; `certLink`, `tsSrc`,
`rcvSrc`, keyed by the mirror `NGhost.sn`), the no-snapshot mode off at raft's level (`NsCap := ns = false`), and
every `raft.*`/`raft.Step`/`step*`/`newRaft` proof. Broken as expected: RawNode/node (step 4), `MemoryStorage`
(step 3), clients.
Step 3 (MemoryStorage, generic in its justifications) built. Step 4 (the node level) stopped part way
(2026-10-29, the user's wrap-up): built and committed are the log level's hand-out lemmas (a `Ready`'s
frozen committed entries, the lend's start at most the snapshot, raft's certified terms `ownRaftLog_certify`
with the height `LogState.dtk`, `FrOk`'s frozen end at most `committed`), `ApiVocab`'s storage vocabulary
(`readyOut`, `ceFrozen`, `snapReceipt`, `advReceipt`, `dlvKeys`), `InvRawnode`, `SnapValidCert`,
`LemmasCeFrozen`; the node level (from `InvRawnodeReady` on), `MemstorageInstance`, `Link`/`Linked`/`Results`
and the API do not build. The unbuilt work is kept as patches (`notes/u8v2/`). Decisions: the static
cluster's variants dropped (U9 ahead of schedule); the boot bundle (`bootStorage`, decision (B)); the API's
`nodeAppliedLb`/`snapGiven` over the per-id table, the delivered bound over `isNode`/`deliveredLogLb`.
Architecture, spec changes and the next steps: `notes/raft-unified-plan.md`, "U8 v2" ("Where step 4 stopped").

## Raft unified, track B: storage (U8) and confchange for clients (2026-10-29, branch `raft-unified-storage`)

Done and pushed: `MemoryStorage.SetHardState` importable; the `confchange`/`tracker` client specs (the U11
section below, from branch `raft-unified-cc`). In progress: U8's storage hold (`StorState.hd`; design and the
open hand-out window in `notes/decisions.md`, "Track B"; spec changes in `notes/raft-unified-plan.md`,
"Spec changes during track B"), WIP on branch `raft-unified-storage-wip` (does not build past `InvRaftlog`).
Not started: the storage-wrapper law.

## Raft unified, stage U11: `confchange`/`tracker` for clients (2026-10-29, branch `raft-unified-cc`)

The importable specs a client needs to validate a change the way raft does (kvreconf's `validConf`) are
in `Proof/go_etcd_io/raft/v3/ConfchangeApi.lean`, which is in `etc/api/raft.txt`:
- `Membership.applyGo` (sealed) and `Membership.Restorable`, with their laws (`applyChange_eq_applyGo`,
  `applyChange_restorable`, `applyChange_asV2`, `confAt_restorable`);
- `ownTrackerM`/`ownCfgPairM` (sealed), with `ownTrackerM_assemble` and `ownCfgPairM_size`;
- the `apiSpec`s of `MakeProgressTracker`, `Restore` and `Changer.{Simple,EnterJoint,LeaveJoint}`.

They are derived from the internal specs (`ConfchangeApiProof.lean`, over `ConfchangeApiImpl.lean`) and
linked in `Linked.lean` (`RaftLink.*_api`). No `sorry` or axiom is added. The client proof (`validConf`)
is not written yet. Spec changes: `notes/raft-unified-plan.md`, "Spec changes during U11's
`confchange`/`tracker` specs".
## Raft unified, track A: U7 (in part) and U9a (2026-10-29, branch `raft-unified`)

- U7: raft takes its own time receipts for `Tick` (`node.Tick.spec` without `tickCredit`) and a
  stepped `MsgTimeoutNow` (`stepIn_intro` without its tick credit). The proposal registry is parked
  (the user reconsidering it; work in `refs/wip/trackA-registry`). Not done: read credits from
  receipts, `SentMsgShape` in the decision cluster, a stamped `MsgTransferLeader` admitted (the
  transfer choice since dropped by the user). Their design is in `notes/decisions.md`, "Stage U7: messages, track A".
- U9a (stopped nodes): see the spec changes in `notes/raft-unified-plan.md`, "Spec changes during
  track A, U7 and U9a".
- Clients broken further: etcd's server (`InvNet.lean`'s `stepIn_intro` arguments), examples/raft/kv
  (`node.Tick` callers pass a `tickCredit` no longer taken).

## Raft unified, track A: the committed conf-entry laws (2026-10-29, branch `raft-unified`)

`committed_emptyV2_joint` and `committed_confDecodes` proved (`InvNodeRule.lean`; reasoning:
`notes/decisions.md`, "Stage U5: the committed conf-entry laws"; spec changes: `notes/raft-unified-plan.md`,
"Spec changes during track A"). U5 is done but for the start specs' `csm.AutoLeave' = false` (U9).
Not started in this run: U7 (messages), U9a (stopped nodes). Clients broken further: etcd's server
(`noopAu`'s commit gives `ev2At`; `isCommittedLogLb`/`apiInvBody` grew), examples/raft/kv (as before).

## Raft unified, stage U5: automatic leaves (2026-10-29, branch `raft-unified`)

Raft's tree builds (`Link`, `Linked`, `Results`, `Api`, `ConfPolicy`, `MemstorageAU`); the only axiom
added to raft's results is the approved `ccDecodeV2_nil`; no `sorry`.
- `raft.appliedTo`'s leave proposal proved (through `Step`'s `MsgProp` branch, no link cycle;
  `LeaveStep`), so `c.autoLeave → role ≠ leader` left `appliedTo`, `appliedSnap`, `raft.Step`; the
  `RawNode`'s `cf.autoLeave = false` and every API premise feeding it gone (`ApplyConfChange`'s
  `m'.autoLeave = false`, `Advance`'s lent snapshot).
- An empty `ConfChangeV2` is a filler again; `opsOf` drops it (`isEmptyV2`, `opsOf_noType2`);
  `ProposeConfChange`'s post `ops ++ opsOf [entry]`.
- Remaining for U5: `committed_emptyV2_joint` (a per-entry record of the leader's configuration at the
  append; `notes/decisions.md`, "Stage U5: automatic leaves"); the start specs' `csm.AutoLeave' = false`
  (U9). Spec changes: `notes/raft-unified-plan.md`, "Spec changes during U5".

## Raft unified, stage U4: joiners (2026-10-29, branch `raft-unified`)

Done in the decision cluster (`cluster_alloc_dec`, its log empty); raft's tree builds (`Link`,
`Linked`, `Results`, `Api`, `ConfPolicy`, `MemstorageInstance`), `etc/api-check.py etc/api/raft.txt
--check`, `etc/gen-interface.py etc/api/raft.txt --check --layout`; no `sorry` or axiom added.
- **Joining:** `joinAuth γ U`, `nodeJoin γ N id`, `joinAuth_join` (with an `isCluster γ N` premise),
  `cluster_alloc_dec` giving `joinAuth γ (listToSet vs)`; `RestartNode.unifiedSpec` takes
  `nodeFounder ∨ (nodeJoin ∗ confAt γ 0 (simple vs) ∗ ⌜vs.Nodup⌝)`, no `cv.ID' ∈ vs`. The ghost state
  of every non-zero id is allocated at once (`allNodeIds`, `InvApiJoin.lean`): no protocol change.
- **Pre-votes:** a node at term `0` has an empty log (`ownStepGhost_term0`, `Protocol/Term0.lean`), so
  the pre-vote premise left `RawNode.Step.spec`, `netP` and `stepIn_intro`.
- Remaining for U4: the bootstrap-log allocation in this cluster (and joiners there, review 3's B10).
- Clients broken by it (not built): examples/raft/kv (`StartCluster.lean`, `deliver.lean`), etcd's server
  (`InvNet.lean`). Spec changes: `notes/raft-unified-plan.md`, "Spec changes during U4"; reasoning:
  `notes/decisions.md`, "Stage U4: joiners".

## The conf-change decision switch: done on raft's side (2026-10-28, branch `raft-unified`)

The frozen spec: `notes/spec-first-study/raft-decisions-spec.md` (its "Spec changes during the stage"
lists the departures); the reasoning: `notes/decisions.md`, "The conf-change decision switch". Scope by
the user: raft's own tree only; clients are repaired later.

**Done** (raft's tree builds: `Link`, `Linked`, `Results`, `ConfPolicy`; `etc/api-check.py
etc/api/raft.txt --check`, `etc/gen-interface.py etc/api/raft.txt --check --layout`; no `sorry` or
axiom added):
- The protocol and the node's ghost state over client decision maps (steps 1-2, `b056769ac1`).
- Snapshots carry decisions: certificates fold over witnessed decisions, the loan records them
  (`SnapLoan.decs`, `loanDec`), `RNMode.foldCfg` folds over them (`d04d84666b`).
- The node loop takes decisions in: A1 is `undecFree` (skipped entries) in `RawNode.Advance`, the
  loop and `node.Advance.specRaw`; `confcP`/`node.ApplyConfChange.specRaw` carry decisions
  (`9af12cd773`).
- The API (`InvNodeRule.lean` over `InvApiDec*.lean`): a cluster whose base decoder decides nothing,
  `ownConfDecisions` (exclusive, timeless; `_excl`, `_lookup`, `_witness`), `confDecided`
  (`confDecided_agree`), `confDecide`, `confAt` over witnessed decisions, `skippedIn` (with
  `skippedIn_noConf`), `cluster_alloc_dec`; `ConfPolicy.lean` (`confPolicy`, `confPolicy_alloc`,
  `confPolicy_decide`); `node.ApplyConfChange.unifiedSpec`/`node.Advance.unifiedSpec` take `skippedIn`
  in place of `NoConfChangeIn`; `RestartNode`/`MemoryStorage.CreateSnapshot` `.unifiedSpec`s unchanged,
  re-proved; `cluster_alloc_rule`, raft's `confPolicy`, `Membership.fold`, `opsOfRule`, `RaftLeave`,
  `ConfRule.Ok`/`clamp`/`validated` gone.

**Broken clients** (not built): examples/raft/kv (its run loop over the rule cluster); etcd's server where
it uses `DynCCPreOp` (`EtcdServer.applyConfChange`), `readyP`/`nodeDriverBusy`, `SnapLoan`. Next: kv
over `ConfPolicy` (spec "Clients"), then the server.

## Raft unified, stage U4a: a cluster with snapshots and reconfiguration (2026-10-28, branch `raft-unified`)

Done, no new `sorry` or axiom: the raft side, and (step B, 2026-10-28) **examples/raft/kv over this
cluster**, `raft_kv_porcupine_safe` re-proved with its statement unchanged (below). New, beside today's
families (`InvNodeRule.lean`, importable, sealed over `InvApiRule.lean`/`InvApiRuleAlloc.lean`):
- `cluster_alloc_rule N vs r`: a cluster of the voters `vs` with an empty log, raft's dynamic mode of
  the rule `r` (`ConfRule.toDec`) from the voters' membership, **outside the no-snapshot mode**, every
  snapshot's data admitted, the registry of the snapshots made allocated
  (`ownRaftGhost_alloc_core_reg`, `Protocol/Facts.lean`: `ownRaftGhost_alloc_core` with the caller's
  `reSnapReg`); its post `isCluster γ N`, `confPolicy γ r`, `confAt γ 0 c0`, `ownSnapsMade γ []`,
  leader transfer on, one `nodeFounder` per voter.
- Candidate 13's shapes over it: `confAt γ k m`, `confDecided γ k d` (`ConfDecision`), with
  `confAt_agree`, `confAt_valid`, `confAt_noConf`, `confAt_decided`, and the interim
  `confPolicy_decide` (the rule's decision; candidate 13's `confPolicyInv`); `ownSnapsMade`,
  `snapMade`, `snapMade_elem`, `snapshotCert_make` (over `confAt`), `snapshotCert_made`.
- The specs' `unifiedSpec` variants over `isCluster`, proved from the raw triples:
  `RestartNode.unifiedSpec` (a founder of `c0` on an empty storage; post with `nodeConfig ⟨0, c0⟩`),
  `node.ApplyConfChange.unifiedSpec` (`confDecided γ k (.apply o')` in place of the decoder),
  `node.Advance.unifiedSpec` (**the snapshot path proved**: after a snapshot `Ready`, `nodeConfig` at
  the snapshot's index and the membership `m` after its committed log, `confAt`, `confStateIs`;
  premises the snapshot's certificate, its index the loan's length, no auto-leave). Linked in
  `Linked.lean` (`wp_RestartNode_unified`, `node.wp_Advance_unified`, `node.wp_ApplyConfChange_unified`).
(2026-10-28, later) The storage half of kv's prerequisite: `storTermsAt st ts` (a new
`StorageModel` field, persistent, with `storTermsAt_intro`; `MemoryStorage`'s `memTermsAt`, kept for
good by the history's new `FloorKept`), and `MemoryStorage.CreateSnapshot.unifiedSpec` (the certificate
at the term `memTermsAt` gives at `i` only), proved and linked (`MemoryStorage.wp_CreateSnapshot_unified`).
(2026-10-28, later) **Step A done**: raft hands out `storTermsAt` at the `advancec` floor raise
(`ownRawNode_raise_floor`, also after a restore since the `Ready`), and `node.Advance.unifiedSpec`'s
post without a snapshot gains `storTermsAt st.storage (st.delivered.map LogEntry.term)`. It rests on a
new invariant: `StorTermsOk` in `FlOk`, over the restore's record `LogState.stb`/`sdt`, with
`SdtTie` in `ownRawNode` framed by `logStoreRec` (`notes/decisions.md`, "Stage U4a", last entry). No
new `sorry` or axiom.
(2026-10-28, later) **Step B done: kv's adequacy over this cluster.** `examples/raft/kv` runs on
`cluster_alloc_rule` with the store's rule `kvRule` (a conf entry's change, decoded) and
`RestartNode.unifiedSpec`; its replicas apply conf entries by `confPolicy_decide` and
`node.ApplyConfChange.unifiedSpec` (every committed one a `RemoveMember` of a non-voter, so the
membership stays the voters'), `Advance` by `node.Advance.unifiedSpec`, take snapshots through
`snapshotCert_make` and `MemoryStorage.CreateSnapshot.unifiedSpec` (the term from `Advance`'s
`storTermsAt`), and read installed ones through `snapshotCert_made` and the store's registry
invariant (`kvSnapInv`, over `ownSnapsMade`). Approved spec changes: `kv.New.spec`, `kv.KV.run.spec`
(a `kvCluster γr` bundle in place of `isStaticCluster ... kvSnapOk`, `nodeConfig` threaded through) and
`isReplica`; `raft_kv_porcupine_safe`, `kv_Main`, `kv_Check`, `kv_StartCluster`, `kv_Put`/`Get`/`Append`/
`Read`, `kv_RemoveMember`, `rkvInv_alloc` and `Results.lean`/`Adequacy*.lean` unchanged; kv's TCB
collection at its baseline. New: `examples/raft/kv/Reconf.lean` (the lemmas), `kv_committed_conf`; kv's
`Link.lean` takes raft's unified variants as `=RaftLink.*` terms (`etc/gen-link.py`'s
`EXTRA_IMPORTS["--kv"]`). (2026-10-28, later) `ownSnapsMade_timeless` added to raft's API: kv opens
`kvSnapInv` without a later credit. Remaining for U4a: a `StartNode` from a bootstrap log in this cluster.
`notes/decisions.md`, "Stage U4a: kv's adequacy over the dynamic half with snapshots".

## Raft unified, stages U2, U3 (done): snapshots in the dynamic mode (2026-10-28, branch `raft-unified`)

U2: the dynamic snapshot certificate is made and read. Raft's names may name a registry of the
snapshots the application made (`RaftNames.reSnapReg`, `none` in every allocation until U4); a
snapshot's data certificate carries its key there (`snapRegOk`), and raft's configuration
certificate says it is at a committed prefix of its length and last term whose fold is its
configuration (`snapAtOk`). `Protocol/SnapCertDyn.lean`: `raftSnapCert_make_dyn` (a committed prefix
is the only full log with records ending at its id). `SnapsMade.lean` (internal, `ApiImpl`):
`ownSnapsMade`/`snapMade`/`snapMade_elem`, `snapshotCert_make`, `snapshotCert_made` over
`RuleNames γ r c0` (the rule and `c0` explicit until U9). Two departures from candidate 12 (a fancy
update; a `SnapListsOk` premise, kept by decision, with derivation laws for clients still to state).

U3a (the model) and U3b (`raft.Step`) done: a restore keeps the configuration index (its prefix
extends the node's committed prefix, from the message's commit fact), so the configuration is the
fold of the full log's prefix also with a snapshot pending (`RInv.cfg` unconditional); conf changes
and apply acknowledgements of a `Ready` handed out before a restore go on with the snapshot pending
(`applyConf`, `advance`); `applySnap` applies a snapshot at or below the boundary (the pending one or
an older one), moving the configuration index there. `raft.Step`'s snapshot acknowledgement is proved
in the dynamic mode too (premise `SnapAckDyn`; `GMove`'s fourth case), and its `MsgStorageApplyResp`
no longer needs no snapshot pending.

U3c done: the dynamic `RawNode` takes, hands out and acknowledges snapshots. `DynNoSnap` is gone
(`RawNode.Step` takes a `MsgSnap` in either mode; `raft.Step` no longer takes `GMode.SnapDyn`: the
dynamic mode's need is the message's certificate, and `StepCDS` asks a snapshot's admissibility only
when its lists name the node); `"%Hsnap"` holds in either mode; `Advance` of a dynamic snapshot `Ready`
supplies `SnapAckDyn` from the certificate at the loan's committed log and moves the configuration
index and configuration to the snapshot's (`advRS`, `RNMode.foldCfg`); it takes the snapshot's
`ConfState` not auto-leave (dynamically, until U5). No new `sorry` or axiom; no exported
statement moved. `notes/decisions.md`, "Stages U2, U3".

U3d done: the node layer takes snapshots in the dynamic mode (`runCfg`, `readySnapData`: a node that
takes `MsgSnap`s is outside the no-snapshot mode, in either mode). The driver's view of the
configuration moves at the `advancec` rendezvous after a snapshot `Ready` (its half in the payload,
back at the snapshot's index and the fold of its committed log, `loanCfg`/`capPay`/`capAns`; `run`
holds `runCfgR` until `RawNode.Advance`). A conf change applied while a snapshot `Ready` is lent (an
entry of the loan's committed log) is supported (`wp_applyConf_dyn` over `rsDlv`). The API's
`nodeDriver` carries the storage's certificate link in a dynamic cluster outside the no-snapshot mode,
and `hsCommitted` says nothing there. `node.Advance.dynamicSpec`'s post (approved): after a snapshot
`Ready`, `∃ m, nodeConfig ⟨index, m⟩ ∗ ⌜confStateIs cs m⌝`, vacuous today (dynamic clusters are in the
no-snapshot mode). No new `sorry` or axiom. `notes/decisions.md`, "Stage U3d". U4 not started (2026-10-28: the user
replaced the fixed `ConfRule` by a TaDa per-entry decision; U4's allocation waits for that design).

## Raft unified, stages U1 and U6m: the conf-change decision, the API's vocabulary (2026-10-28, branch `raft-unified`)

The protocol's decoder gives a decision (`CCDecision.apply op | reject`; a rejection keeps the
configuration), and `StepR.advance`/`applyConf` pass rejected conf entries (`NoUndecConfIn`); every
existing decoder applies, so nothing above the model moved. The unified API's configuration
vocabulary (`ConfRule`, `Membership.fold`, `RaftLeave`, `opsOfRule`, ...) is in `ConfRule.lean`
(importable) with its laws proved, and its bridge to the model (`ConfRule.toDec`, `cfgFold_toDec`) in
`ConfRuleDec.lean`; no spec uses them yet (U6, U9). `notes/decisions.md`, "Stages U1, U6m".

## Raft unified, stage U0: the configuration switches at appliedSnap (2026-10-28, branch `raft-unified`)

Raft translated from the fork's local `raft37-goose-lean-a2` (`565c2bd`, not pushed: the pin moves
with the user's approval), which switches to a snapshot's configuration when it is applied (the fix
of `issues/raft-snapshot-during-apply-stale-confchange.md`). Re-proved at it, no new `sorry` or axiom:
`raft.restore` keeps the configuration, `raft.appliedSnap` rebuilds the tracker (a follower, the
`ConfState` well formed, `SnapScope`); `raft.Step` switches after a snapshot's acknowledgement
(`SnapAckOk`), not after a `MsgSnap`; the model's `StepR.applySnap` installs the snapshot's
configuration, `snapRestore` no longer does (`RInv.cfg` with no snapshot pending); the `RawNode`
keeps `SnapFol` (a pending snapshot is a follower's, `SnapRoleBack` in every step's `PreCandStep`) and
the pending snapshot's `ConfState` naming a node (`pendKsn`, `loanCom`). Statements and reasons:
`notes/decisions.md`, "Stage U0". Left for U3: conf changes applied while a snapshot is pending
(`StepR.applyConf` still requires none).

## `examples/raft/kvreconf`: snapshots and reconfiguration together, Go only (2026-10-28, branch `kv-snap-reconf`)

A key-value store on `raft.Node` whose test program is meant as a specification of how an
application may use raft (the package's comment): every choice the application may make is made at
random (`primitive.RandomUint64`), so that its executions cover the interleavings of requests with
snapshots and configuration changes. The target of the unified proof (D1 below: the proofs' modes
take snapshots or reconfiguration, not both).

- bootstrap by `StartNode` (1 to 5 voters); newcomers by `RestartNode` on an empty `MemoryStorage`;
  removed replicas keep running (they may be added back with their old log); raft's options random
  (`PreVote`, `CheckQuorum`, `StepDownOnRemoval`, message and inflight limits, tick rates);
- snapshots after any applied entry (mid-Ready) or Ready, compaction to any allowed index, a
  storage that may answer `ErrSnapshotTemporarilyUnavailable`;
- one to three proposers of random conf changes at random times through random replicas (simple
  and joint, `ConfChange`/`ConfChangeV2`, every transition, explicit leaves, junk), unserialized; a
  replica applies a committed change only if raft's `confchange` accepts it on its configuration
  (`validConf`), and otherwise rejects it by not calling `ApplyConfChange`;
- the network drops, duplicates, delays and reorders; random transfers, `Campaign`,
  `ForgetLeader`, `ReportSnapshot` outcomes;
- clients: Put and Get through the log, Read by `ReadIndex`, retried at random members with the
  same operation id.

`kvreconf.Main`: runs it and panics unless porcupine answers Ok (the adequacy target);
`TestRounds` and `go run ./cmd/kvreconfcheck -rounds N` also check convergence and coverage. Not
durable: `MemoryStorage`, no crash or restart (the user's scope).

Found while writing it:

- [issues/raft-snapshot-during-apply-stale-confchange](../issues/raft-snapshot-during-apply-stale-confchange.md)
  reached in a full cluster: raft panics in `applyConfChange` (1 of 17 rounds on the pinned raft).
  With the issue's fix ported to the fork (`notes/raft-conf-lag-model/fork-v3.7-applied-snap-config.patch`,
  `patch -p1` on `raft37-goose-lean-a1`; raft's tests and the fix's regression test pass), 15 rounds
  passed. A local fork branch, `raft37-goose-lean-a2` (`565c2bd`, on `c8217eb9`), in a checkout
  at `.lake/raft-fork` of the worktree (not pushed; the patch is its `format-patch`); the raft pin is
  unchanged (`etc/goose.py --src raft=.lake/raft-fork` translates from it).
- [nonissues/raft-snapshot-without-recipient-livelock](../nonissues/raft-snapshot-without-recipient-livelock.md):
  a newcomer added after the storage's latest snapshot is sent it forever once the log is
  compacted (with random snapshots, a later one ends it).
- Stopping a removed voter as soon as some replica applied its removal can leave the remaining
  voter, which has not applied it, needing its vote forever (why removed replicas keep running).
- `examples/raft/kv`'s transport steps a forwarded `MsgProp` with `context.Background()`; `Node.Step` of
  a `MsgProp` blocks while the target knows no leader, which in `kvreconf` blocked a candidate's
  loop before it handled the Ready persisting its own vote (fixed there with a 5ms step timeout).
  `kv`'s is the same pattern (partial correctness: a hang is no violation; not observed).
- `MaxSizePerMsg: 0` with `MaxCommittedSizePerReady: 0` panics
  (`issues/raft-zero-max-size-per-msg.md`); the random options avoid the pair.


## The node API's specs in the per-function files (2026-10-28, branch `node-api-cleanup`)

`notes/decisions.md`, "The node API's specs in the per-function files". The clean node API is now raft's
spec of each function: `Spec/go_etcd_io/raft/v3/<fn>.lean` holds the triple `NodeApiDraft.lean` stated
(`StartNode`, `RestartNode`, the eleven `node.*` methods), `Proof/go_etcd_io/raft/v3/<fn>.lean` proves
it (the old triple over raft's internals and its proof `private` there, `specRaw`/`wp_raw`, and the
wrapper from `NodeApiImpl`). The API module is `InvNode.lean` (sealed predicates and laws;
`node.wp_readyRecv` a law); the implementation `InvApi.lean`/`InvApiDyn.lean`, internal; the older
sealed node API `InvNodeChan.lean`, internal. Deleted: `NodeApiDraft.lean`, `NodeApiImpl.lean`,
`NodeApiImplDyn.lean`, `node__ReadIndexReq.lean`. Clients (kv, the server, the eight examples) dropped
`Draft.`; kv's `Link.lean` is generated again.

- **Kept for now (D1):** `StartNode`, `node.Advance`, `node.ApplyConfChange` have `spec` and
  `dynamicSpec` (one spec file each, `wp_proof`/`wp_proof_dynamic`; the latter linked in
  `Linked.lean`), until a cluster takes both snapshots and reconfiguration (next: start from the
  static, snapshot-taking proof and add reconfiguration to it).
- **Follow-ups (D4):** the other variant triples (`MemstorageAU.lean`, `raft.applyConfChange.specS`,
  `confchange.Restore.specE`); a clean `node.ForgetLeader` spec (its spec is still over `isNodeChan`,
  off the importable list).
- No statement a client sees changed but for the `Draft.` prefix, and `node.readyRecv` is a law
  instead of a spec; no axiom or `sorry` moved.

## etcd's server on raft's node API: the port (2026-10-27, branch `server-port`)

Porting `Proof/go_etcd_io/etcd/**` off raft's internals onto the node API (`NodeApiDraft.lean`).
Design: `notes/decisions.md`, "etcd's server on raft's node API".

**State:** every server module builds, the server's `Link.lean` and `Results.lean` included (`lake
build`: everything but the examples). `etc/api-check.py etc/api/raft.txt --check`: 0 errors. No
server module names raft's internals (`rLog`, `isCommitted`, `raftCommitInv`, `RaftNames`,
`NodeNames`, `isRaftMsg`, `termLB`, `rdCred`, `stepP`, ...) but in history comments; the server's
modules that read them were ported or deleted (`SnapSendBundle.lean`, `snapBranch_send`,
`srvRLogLb_dlv`, `snapLocal_of_saved`, raft's allocation continuation `srvBootClient*`/
`srvRaftBoot*_alloc` and its standing update `kv_noop_au*`/`srvNoopAu_to_noopAu_of`). The node
API's linked results enter through `NodeApiLink.lean` (`srvApi_wp_*`, a linking module: it imports
raft's `Link.lean` for `MemoryStorage.wp_Snapshot`).

**The examples, ported (proposed premises; 2026-10-27):** `examples/lib/etcdstart` and the nine examples
build on the ported server (full `lake build` green). Their adequacy theorems' premises changed in
the shape proposed here, on this branch only, for the user's review: `notes/examples-premises-review.md`
(each statement's before/after; one sentence per changed premise). `bootstrap`'s contract at every
`SrvRaft` of the cluster (`γ.vs = ps`, `γ.dyn = false`, `γ.boot = toEntries boot 0`, at `⟨γ.reg⟩`,
the contexts `ctxs` a parameter); the boot facts as `BootLog ps ctxs boot` plus each entry a
`ccBootOk` conf change of id `0`; `bootMarshal` a premise of its own (the cluster allocation's).
Found: `SrvRaft.reg` is cluster-wide but `NewServer` takes the registry's full authority per member,
so a three-member cluster gives each member `{γ with reg := regᵢ}` (`common.alloc3`), and
`v3rpc.memberOf` compares raft names up to the registry; the clean fix (the registry back in the
member's names) is server-side, not done.

**The server's statements that changed** (beyond the node API vocabulary): `NewServer.spec`/`specM`
(over `SrvRaft`, static clusters, the node's boot token, `srvRaftLogInv`, the cluster's read
credits, `MemStorReg ⟨γ.reg⟩` inside); `bootOk`/`bootstrapContract` (the peers' contexts a
parameter, `memCertAuth`, fewer than `2^62` peers, no raft modes); `NodeStartSpec` (over `SrvRaft`,
the peers' slice not given back, the installer takes the read contexts' invariant);
`isServerRun`/`srvBuilt`/`isServerBuilt*`'s `HEr` (a dynamic cluster's start: `γn.pre = []`,
`ai₀ = 0`); `srvEr`/`srvErM` (no budget names); `node_contract_ifc` (the read contexts' invariant,
not `srvRaftLogInv`); `server_cluster_alloc_on`/`server_member_alloc_on`.

**Draft items added to `NodeApiDraft.lean`** (since proved, some changed: "The server port's draft
items, proved", below; as drafted, sealed, `sorry` unless noted): `isCommittedLogLb_length`,
`readCredits_timeless` (proved), the instance-free laws `isCommittedLogLb_mono'`/`_agree'`,
`ownCommittedOps_lb_prefix'`, `readStateOk_used'`, `readCredits_split'`, `readCredit_eq'` (proved),
`readCtxAfter`/`readCtx_commit_after`/`readStateOk_after`, `noConfChangeV2`/`noConfChangeV2_filler`/
`noConfChangeV2_alloc`, `isReadyChan_recvAu`, `readyFits`/`readyFits_alloc`/`readyRest_fits`,
`sentMsg_snapshot`, `msgCredits_none` (proved), `bootedCluster` (sealed, defined) with
`nodeBoot_booted`/`nodeDynamicBoot_booted`, `stepIn_intro_booted` (a pre-vote request and a
forwarded proposal of any context: etcd runs with `PreVote`).

## The server port's draft items, proved (2026-10-27, branch `raft-api`)

`origin/server-port` merged into `raft-api`; every draft item the port added to `NodeApiDraft.lean`
is proved over the implementation (nothing there is `sorry`), and the port's proposed changes are
applied. Design: `notes/decisions.md`, "The server port's draft items, proved; fillers are empty
normal entries".

- Proved as drafted: `readCtxAfter`/`readCtx_commit_after`/`readStateOk_after` (`ctxs` records the
  log committed before a context), `readyRest_fits`, `sentMsg_snapshot` (`sentMsg` carries a
  `MsgSnap`'s certificate), `bootedCluster` with `nodeBoot_booted`/`nodeDynamicBoot_booted`.
- Changed: `isCommittedLogLb_length` takes `readyFits` (as drafted not provable: committed logs are
  bounded only by the receipts past the bootstrap log); `readyFits` is `receiptBound GF + |boot| ≤
  2^61`, given by `cluster_alloc`/`dynamicCluster_alloc` under that new premise (`readyFits_alloc`
  retired); `isReadyChan_recvAu` takes the driver token before naming the channel.
- **Fillers are empty normal entries** (raft's `Filler`, the API's `LogEntry.isFiller`): an empty
  `ConfChangeV2` is a tracked proposal. `noConfChangeV2`, `noConfChangeV2_alloc` (unsound as
  drafted) and `noConfChangeV2_filler` retired for the pure `LogEntry.isFiller_normal`.
- Applied: `stepIn_intro` takes `⌜¬ MsgPreVote⌝ ∨ bootedCluster γ` and no context premise
  (`stepIn_intro_booted` retired); the laws free of `[StorageModel GF]`/`Assumptions` omit them (the
  primed copies retired).
- Raft's internals touched: `Filler`, `noopAu`/`propAu1` (their commits carry the entry's receipt
  bound; fired in `LeaderCompleteness`), `BootLogOk.wf`. A local `recvAu_wand_fupd`
  (`notes/perennial-changes.md`).
- kv and the server adapted (`deliver.lean`, `Lemmas.lean`; `InvNet`, `raftNode__start`,
  `InvRaftNode`, `SrvRaftLog`, `NewServerAlloc*`).

## Raft's node API for etcd's server, implemented (2026-10-27, branch `raft-api`)

The draft's section "What etcd's server needs" (`NodeApiDraft.lean`; the draft:
`notes/status-history.md`, "Raft's node API for etcd's server, drafted") implemented and proved,
nothing in `NodeApiDraft.lean` `sorry` (`notes/decisions.md`, "Raft's node API for etcd's server:
implemented"). The implementation: `NodeApiImplDyn.lean` (memberships over `confchange`'s
canonical state, `stOf`; `isDynamicCluster`; `dynamicCluster_alloc` over
`ownRaftGhost_alloc_core` in the dynamic, no-snapshot mode; `nodeConfig`, `deliveredLogLb`; the
dynamic `StartNode`/`ApplyConfChange`/`Advance`; `ReportUnreachable`/`ReportSnapshot`;
`sentMsg_replaceSnapshot` from `isMessage_snap_recontent`), and in `NodeApiImpl.lean`:
`Cluster.mode` (the nodes' mode) and `Cluster.nodeTab` (a dynamic node's configuration names, so
that `nodeDriver`, `nodeConfig` and `deliveredLogLb` agree), `NodeOk` admitting dynamic nodes,
`nodeDriver` keeping the committed log delivered and, for a dynamic node, its hard state's witness
(`hsCommitted`), `committedAtTerm` (`commitWit_len`: a commit witness names a committed log as
long as its index), `snapshotCert` recording raft's snapshot mode.

Statements changed (the server port's interface): `sentMsg γ N src st` names its sender
(`sentMsg_appFrom`), `readyRest γ N id ...` its node, `node.readyRecv.spec` takes the node's
`isNode`; `node.Advance.spec` takes `isStaticCluster`; `cluster_alloc` takes `transfer`;
`nodeDriver_hardStateCommitted` takes `isDynamicCluster` (in place of the snapshot-loan
exclusion); `sentMsg_replaceSnapshot` takes the committed log up to the new snapshot, whose last
term is the snapshot's. Not done (unprovable from raft's allocations): `cluster_alloc_static` with
leader transfer off, `dynamicCluster_alloc_empty`, `nodeDynamicRestartBoot`,
`RestartNode.dynamicSpec` (raft's no-transfer and no-snapshot modes need a bootstrap log). kv
adapted (its `sendSpec`/`deliver` over any sender). Raft's trust base unchanged (13 axioms, 0
`sorry`); `raft_kv_adequate` reaches no `sorryAx`.

## The key-value store on the implemented node API (2026-10-27, branch `kv-port`)

`examples/raft/kv` merged with `raft-api` (`cac26071e8`, the node API implemented, `NodeApiDraft.lean`
with no `sorry`). `lake build ...kv.Results ...kv.AdequacyLinked` is green and no kv result reaches a
`sorry` (`raft_kv_adequate`, `kv_Put`, ..., `kv_Main`: none).

- `KV.Read`: `Draft.readStateOk_ctx` as proved (a ghost update, given the applier's committed log
  `ap` at least `i` long; two later credits from `wp_auto_lc 2` strip `▷ ▷`).
- `run` applies committed conf changes again, as the Go code does: a type-`1` committed entry is a
  requested one (never a filler), so in `ops` (`ownCommittedOps_lb_prefix`), whose conf changes are
  `RemoveMember`'s (`kvCore`'s new `RmReqs`, `kv_committed_cc`); its bytes decode (`proto.Unmarshal`)
  to `rmCC id` and `node.ApplyConfChange` takes it (static cluster, `CCShrink`); `reconf` is set and
  no more snapshots are taken. `isStaticCluster_normal` (false) is gone, and kv needs no filler law.
- **`KV.RemoveMember` takes a premise, `RmShrink id`**: the change it proposes is a `CCShrink` of
  `kvVoters` (it keeps the voters, dropping at most a learner), i.e. `id` is not a voter. Raft's API
  covers `ApplyConfChange` only for such changes in a static cluster; the premise is unsatisfiable
  for a voter, which is what `RemoveMember` is for in Go (`TestRemoveMember` removes replica 3), the
  way the earlier proof's `CCAllowed` premise was in the static cluster. Removing a voter needs a
  dynamic `ApplyConfChange` in the node API. `kv_ccAu` takes it, `RmReqs` carries it.
- `StartCluster` drops the read credits `cluster_alloc_static` now hands out (its spec gives the
  client none; `Main` does not read).

## The node API over an abstract log, implemented (2026-10-27, branch `raft-api`)

`Proof/go_etcd_io/raft/v3/NodeApiImpl.lean` (namespace `ApiImpl`) implements the API
(`NodeApiDraft.lean`) over raft's internals; the draft's predicates are sealed over it and every law
and spec of the draft is proved (no `sorry` left in the draft; `#print axioms` of its specs: raft's
existing trust-boundary axioms only). Its pure vocabulary is `NodeApiVocab.lean` (with `strip`, a raft
log as the client sees it).

- **Ghost state** (`Cluster`): raft's names, two monotone lists of `LogEntry` (`full`, the committed
  log; `ops`, its requested entries, halved between the client and the adapter), the read contexts
  (`ctxs`, ghost map `c ↦ γq`), the cluster's term budget, the trivial predicate's name (`trueQ`).
  The adapter's invariant `apiInv` (at `N .@ "api"`; raft's commit invariant at `N .@ "raft"`) holds
  raft's client half `rLog`, the authorities, and the fresh-token authorities with what the adapter
  registered and deposited. `isCommittedLogLb` is `l = []` or the two lower bounds.
- **Every cluster is static and takes snapshots** (`StaticNames`: raft's static mode, `reNoSnap =
  false`, leader transfer on, no snapshot directory, `reSnapOkRaw = sokOf snapOk`, `reCertNs = N`):
  `cluster_alloc` (bootstrapped, `StartNode`) and `cluster_alloc_static` (empty, `RestartNode`) both
  give `isStaticCluster γ N vs snapOk`, `leaderTransferOn` and the read credits. Every node takes a
  `MsgSnap` (`snapIn`; `NodeOk`). A client that wants no snapshot picks `snapOk := fun _ _ => False`.
- **Snapshots' certificates.** `snapshotCert` is raft's configuration certificate and the data's over a
  committed log the client knows (`isCommittedLogLb`), so `snapshotCert_data`/`snapshotCert_static` are
  plain entailments; it converts to and from raft's `raftSnapCertD` within `N`. `storageCertLink` is
  the two wands of the draft; it gives raft's `storCertOk` because raft's certificate namespace
  (`RaftNames.reCertNs`, new: commit `e63dee0352`, as `reNs` for the commit invariant) is the
  cluster's whole `N` (the conversion opens the adapter's invariant, inside `N`). A `MemoryStorage`'s
  registry (`storageCertInv`) is at `N .@ "cert"`.
- **`readyRecv`**: the loop's new state stated, by a `match` on the `Ready`'s snapshot loan: `delivered ++
  ce`, or the committed log up to the snapshot (`strip l.dlv`); the hard state `phsNext st.hardState h`;
  busy with `(es, L)`. `readyRest`/`readySnap` take `es h L`. The snapshot case is proved
  (`node_ready_receive`, `readySnapData`; the certificate from the storage's link).
- **Changed statements** (all proved): `readStateOk_ctx` (an update within `N`, given a committed lower
  bound at least `idx` long, `▷ ▷`); `cluster_alloc` (`|={E}=>`, the receipts' bound, `ps ≠ []`, `0 ∉
  ps`, `bootMarshal`, `snapOk`; out: read credits, `isStaticCluster`, `leaderTransferOn`; `nodeBoot γ N
  ps ctxs id`); `cluster_alloc_static` (+ read credits); `StartNode` (`storageCertLink`, not `storCap`);
  `node.Advance` (no premise on conf-change entries: raft's static mode needs none);
  `readyRecv`/`readyRest`/`readySnap` (above); `isStaticCluster_normal` removed (false: a client may
  propose conf changes, which commit). New: `readCredits` (+ `_split`, `readCredit_eq`),
  `node.ApplyConfChange.spec` (static: `CCShrink` of the voters, the voters' `ConfState` back).
- **Not done: `isStaticCluster_filler_normal`** (every committed filler of a static cluster is
  normal). Not provable from the trust base: `ccDecodeV2` is opaque, so an empty `ConfChangeV2`
  (bytes `[]`) a client proposes may, for all the proof knows, decode to a change with changes, which
  the leader accepts outside a joint configuration (`raft.go:1335`) and which then commits as a type-2
  filler. Proving it needs both protobuf's fact that `[]` decodes to the empty message (a trust-base
  change, the user's decision) and a static-mode record of `stepLeader`'s choice on the log's entries
  (`StepC.propose` allows any `PropRepl` replacement today). kv needs no such law: it applies only
  normal entries and type-1 conf changes.
- Raft: the allocation's continuation learns `reNs`, `reCertNs` and the boot registrations. Trust base
  unchanged (13 axioms, 0 sorries).

## Proposals keyed by type and data; fillers only fire `noopAu` (2026-10-27, branch `raft-api`)

For the node API redesign (`Proof/go_etcd_io/raft/v3/NodeApiDraft.lean`), where the client gives an
update only for entries it requested, raft's proof now tracks every entry but a **filler** as a
proposal:

- **Fillers.** `Filler ty d`: `d = []`, of type normal (`0`) or `ConfChangeV2` (`2`)
  (`Protocol/Ghost.lean`). `propDataIs γ e none` is `Filler ∧ CCDecodes`. The decoding conjunct is
  needed by `propData_ccEnts`; `ccDecodeV2` is opaque, so an empty `ConfChangeV2` is not known to
  decode. Only fillers fire the standing `noopAu`.
- **Keys.** The registry's key is `entKey ty d = u32Le ty ++ d`, which is injective (`entKey_inj`).
  `propDataIs γ e (some k)` is `entKey e.Type' e.Data' = k ∧ ¬Filler ∧ CCDecodes`, with
  `deposited γ k`. `entTk` is the key's ticket for a non-filler. Every non-filler is tracked:
  normal entries with bytes, conf changes, the bootstrap entries.
- **The bootstrap entries** are registered at allocation (`boot_register`, `Protocol/Facts.lean`):
  - Each is a proposal with the trivial result predicate and one deposit, already appended at its
    index.
  - The client gets the fresh-token authority at `bootFresh L` (`allocClientGen`,
    `allocClientBoot`).
  - `BootWf L` (no `ccOk` any more) asks for no filler and distinct keys. `BootLogOk ps bootLog`
    (no `ccOk`) gives them with `ps.Nodup`, a new premise of `ownRaftGhost_alloc_boot`.
- **Specs:**
  - `node.Propose`: `⌜data = []⌝ ∨ propArg γ (entKey (W32 0) data) Q`; the old `data ≠ []` is gone.
  - `node.ProposeConfChange`, `RawNode.ProposeConfChange`: `ccPropArg γ o` (`ApiVocab`) replaces
    `CCAllowed`. Once `o` is marshaled to `bs`, a `={⊤}=∗` step gives either `Filler` or `propIs ∗
    propAu1` for `entKey ty bs`. It is deposited by `cc_propose_ghost`. A refused change's ticket is
    dropped, and its update never fires.
  - `RawNode.Propose` lost its `data ≠ []`.
- **`reCCOk` is unused.** It is still a `RaftNames` field set by the allocation. Removing it would
  ripple through the allocation statements and the clients.
- **Clients (kv, etcd server) are not updated.** They are expected to break on this branch:
  `CCAllowed`, `BootLogOk`'s arity, `allocClient*`'s `bootFresh`, and `propArg`'s key.

## Raft's signature, stage 1: the node API (2026-10-26, branch `raft-modsig`)

`notes/decisions.md`, "Package signatures, enforced by Lean's module system". In short:

- **What a client sees:** `Spec/go_etcd_io/raft/v3/Api.lean` is what a client of raft imports.
  The API modules `InvNode` and `InvNodeCtx` import raft's internals non-publicly.
- **What is sealed:** the node's channel and ghost machinery is `@[no_expose]`: `isNode`,
  `nodeDriver`, `nodeDriverBusy`, `readyP`, the channel protocols, `nodeCfg` and `dlvLb`. Raft's
  own proofs `import all InvNode`.
- **Where the vocabulary went:** what the API's statements use moved out of the internals into
  `ApiVocab`. `Linked` (`RaftLink`) re-exports the linked results that proofs outside the linking
  files use.
- **New laws, replacing the clients' unfolds:** `isNode_id`, `isNode_commitInv`,
  `nodeDriver_isNode`, `readyP_take(_ns)`. The server's `rn_ready_recv` no longer re-derives
  raft's ghost step.
- **Checked:** (then `etc/sig-check.py`; now `etc/api-check.py etc/api/raft.txt --check`) no module outside raft
  reaches `InvRawnode`, `InvRawnodeReady`, `InvRawnodeC`, `InvNodeRun`, `InvBoot` or `InvRaftPhys`
  (1099 did before). Its 20 warnings are other packages' non-linking modules that import a linking
  file.
- **Then (2026-10-26, the user's choice):** an importable list per package (`etc/api/raft.txt`,
  `etc/api-check.py`, replacing `sig-check`) and a generated interface of the listed modules
  (`etc/gen-interface.py`, `interface/`), with layout checks; the class prototype removed
  (`notes/decisions.md`, "Package APIs").
- **Unchanged:** no statement and no trust base.
- **Open:**
  - The protocol and `Storage`/`MemoryStorage` vocabulary is still transparent.
  - `NodeNames` is still a structure.
  - The `RawNode` specs are outside the signature.
  - The linking-file imports above.

## Review of raft's public specs (2026-10-26, branch `worktree-raft-spec-review`)

`notes/raft-spec-review.md` has the findings, and its second part a modularity review: nothing but `ownRaftPhys` is sealed; the Storage contract carries raft's proof protocol (it changed at about ten stages, each re-opening the storage instances); the server and kv unfold `isNode`/`nodeDriver`/`netP`/`fwdP`, re-proving the Ready receive and the message hand-off. In short:

- **Raft's specs:** no raft spec is wrong or vacuous. The raft collection rests on 13 axioms and
  no `sorry`. `isCommitted_agree`, the proposal tickets and `readStateOk` give agreement,
  at-most-once updates and linearizable reads.
- **Open, high: `rnStopOkStarted` is false in the model.** It is the server examples' premise
  (`NodeBridge.lean:111`), and `isNode` gives `stop` the payload `False`, so no `Stop` step can
  keep the handshake invariant. `etcd_putget_safe` and the other closed theorems that take it through
  `Hprem` are therefore vacuous. D19r (A) restated the old premise for the same reason. Fixing it
  is a decision on a trusted statement: prove `node.Stop` (a stoppable node model) or make
  `onStop` unreachable and drop the clause.
- **Open, medium:**
  - No current theorem shows that a bare `MemoryStorage` meets the `Storage` contract, which the
    server's premises need (deleted in `9bfc967717`).
  - The server's `□` `InitialState` closure cannot be derived from `MemoryStorage.InitialState`'s
    spec (suspected).
  - `RawNode.Step` takes no `MsgProp`.
  - Nine `RawNode` specs are used by no proof.
  - No restart from persisted state.
- **Low:** a list of headers whose prose has drifted from the statements.
- **Filed:** `nonissues/raft-compact-past-snapshot.md`, with a reproduction.

## watchkv over the KV's specs, without the adapter (2026-10-26, branch `watchkv-no-adapter`)

A first step toward removing the clients' model adapter (D48): above the KV's API a proof sees only
`isKv`/`isKvWatcher`, the public specs (`kv.Put.spec` through `client_Put_kv`,
`watcher.Watch.spec`) and its own invariant; members appear only at the server's start and in the
boundary lemma `client.isKv_of_newClient` (`client/v3/KvOfNew.lean`: `New`'s client of a started
member's endpoint, refusal-free, is `isKv api γk false`).

- `examples/lib/etcdstart`: `Writer.spec` over `isKv` with the caller's write update family and logged
  fact (`QW`, `OkF`; the lock invariant `wsInvF w OkF`, `WritesF.lean`); `Collect.spec` generic in
  the response's fact (`isRespChan ch γ Ok`, `RespChan.lean`: the clients' model's
  `watchRespOk` or the Watch spec's reads of the state, `stateOk`).
- watchkv: `Writes.lean` (`wkInv γk γc P`: the state's half, its changes' list, the plan's fact;
  `wk_write_au`, `wk_read_au`, `wkRevAt`, `okFactW`, `checkOk_of_wk`), `StateEvents.lean` (pure:
  a watchkv log's revision events, `revEvents_plan`, `rangeEvents_plan`), `StateResp.lean`
  (`resp_state`, `Collect`'s premise from `watchStateRespOk`). `WatchFacts.lean`/`WatchModel.lean`
  are gone (the parts cachekv uses moved to `cachekv/CacheFacts.lean`; linkv3p has its copies).
  `watchkv_Main`, `etcd_watch_safe` unchanged.
- cachekv and linkv3p's `MainWatch` stay over the adapter (cachekv's writers now through
  `isKv_of_newClient` and `okFactKM_of_write`).
- Open: watchkv's `Main` imports the client's `Link` (some instance or simp lemma the loop's
  `wp_if_destruct` needs comes through it, as before through `KMWatch`); not narrowed.

## The client's KV specs over etcd's whole KV state; the libraries over them (2026-10-26, branch `worktree-kv-stated-specs`)

`notes/decisions.md` D44 (one stated gRPC spec per KV method, the client's `kv.Put`/`Get`/`Delete`/
`Do` and `txn.Commit` over one cluster-level `isKv kv γ dup` with the caller's atomic update written
in the spec, `□?dup`), D45 (no workload: the client spec supports what the proof supports; a
client's own facts in its invariant; no built-in restriction on the raft log), D46 (the state
multi-revision), D47 (`KVState ⟨compacted, base, changes⟩`: each revision's changes, in order; a
watch as repeated reads of the state) and D48 (the clients' model of etcd an adapter over the KV
state; the replies say their state is a well-formed small log's).

- The server, the client library (`KVService`, the specs, `Results`), the cache, recipes,
  concurrency, leasing, kubernetes, k8s's etcd3 store and every example build. `SrvWorkload`,
  `KVNames.wl`, the `writes` predicate, `srvNoDupKeys` and the examples' workloads are gone.
- `watcher.Watch.spec` is the watch as repeated reads of the KV state (`watchStateElem`: each
  response one firing of the caller's read update, its events exactly the state's range events,
  a progress notification at or past the position, which moves to it), proved over the client
  watcher's pipeline (the positions' facts `posQ`, `cur2Places`).
- The KV replies say their state is a well-formed small log's (`kvLogOk`, a write's state after
  too; a moving watch response `kvLogOkTo` through the new position), from the receipts' bound in
  `isKv` and `srvKVFacts`.
- The clients' model of etcd is an adapter over the KV state (`client/v3/EtcdModelKV.lean`,
  `etcdModelOfKV γ`, invariant `kmInv`, with an application's property of the changes `γ.W`), and
  the libraries' contracts are proved from the public specs at it: `KMGet` (`isEtcdKVE`,
  `isEtcdKVTodo`: linearizable gets only), `KMPut` (`isEtcdPutKVTodo`, with `kmPutRestTodo` for the
  puts the spec cannot serve: leased ones, and `IgnoreValue`/`IgnoreLease` ones of an absent key,
  which `kv.Put.spec` lets succeed without writing although the server answers `ErrKeyNotFound`:
  stating in `putStOk` that a successful put wrote would leave only the leased ones;
  `isEtcdDeleteKVTodo`, with `kmReachedAt γ 1`), `KMTxn` (`isEtcdTxnKVTodo`, with `kmReachedAt γ 1`
  and `kmTxnUncoveredTodo`: serializable read-only transactions, leased or `IgnoreValue` writes),
  `KMWatch` (`isEtcdWatcher`, `isEtcdProgressNotifier`), `KMClient` (`isEtcdClient`,
  `isKv_of_regs`). The cache's end-to-end results (`cache_end_to_end_client`, `_new`) and the
  recipes' (`queue_vertical`, `isEtcdRecipesClient_of_km`) are over the adapter; watchkv, cachekv
  and linkv3p's `MainWatch` keep their plan's fact in `γ.W`.
- Open: the recipes' range watcher (`isEtcdRangeWatcher`, single-key watches) is a premise: the
  Watch spec covers prefix watches only; generalizing it is about half a day (`cplCond`,
  `covers_prefix`), then the header's ownership, `rev = 0` and the cursor on progress (one to two
  days). STM's reads, the serializable ones too, are connected at a deployed client
  (`etcd_dist.isEtcdSTMClient_of_new`, 2026-12-24), not over `kmInv`: a serializable read
  fires no update, but `txn.Commit.spec` says its reply is of a state the KV has
  been in (`client.kvPast`), as `kv.Get.spec` does since 2026-12-22, and that each get of a
  read-only transaction reads the revision it names, one that state has (`client.txnRespsAt`,
  `txnRunRes`; `srvRunTxn`, the state's own reads, where no get names one, `txnRespsAt.run`). That covers
  `SerializableSnapshot`'s and `Serializable`'s later gets, at the first read's revision (`WithRev`).
  The server-model bridges that no result uses any more (`ServerKV*`'s server
  theorems, `v3rpc.etcdModelOfServer`'s client-side uses, `InvServerKV`) are left for a clean-up.
- Trust base: unchanged (`etc/tcb-report.py --check`, before the merge of `lean`).

## The server's token facts (E2c) (2026-10-25, branch `auth-e2c`)

The auth plan's E2c (`notes/auth-plan.md`; `notes/decisions.md`, "E2c of the auth plan"): the
server-side facts E2b found `Main` needs.

- **The context's own token**: `AuthInfoFromCtx`'s auth info is `nil` or bound to the token the
  request context's incoming metadata carries (`auth.ctxTokenOf ctx`, over the opaque
  `metadata.incomingOf`; `FromIncomingContext`'s trust-boundary spec and `rpctypes`' token-key
  initializers say more, same axioms). `ctxBound`, `ctxBoundOrTLS`, `principalBound`,
  `principalBoundI`, `adminOutB`, `authedOutB` and the guards' bound variants take the context.
- **One user per token** (`tokIssued_agree`): `tokIssued` keyed by the token, issuing spends the
  exclusive right (`tokFresh`), the authority keeps each issued token's spent right.
- **The simple shape** (`tokIssued_shape`): every issued token is `<prefix>.<raft index>`; the bad
  token was issued to no one (`tokIssued_badToken`, `authkv_badToken_not_issued`).
- Trust base unchanged (718 axioms, 5 sorries).

## The end-to-end auth example (E2b) (2026-10-25, branch `auth-e2b`)

The auth plan's E2b (`notes/auth-plan.md`; `notes/decisions.md`, "E2b of the auth plan").

- **The program** `examples/etcd/auth` (project `authkv`): one member with the simple token
  provider, auth set up and enabled through a client (`SetUp`), four principals (`u` with role
  `r` on `[a, b)`, `v` with none, no token, the token `badtoken`) running puts, ranges, deletes,
  transactions (both branches, nested) and watches inside and outside `[a, b)`; `Main` panics if
  a refused request returned no error, a reply holds a key its principal may not read, or root's
  watch of the history shows a write its principal was not permitted. Go test passes, also under
  `-race`; translated; its `Init`/`PkgTable` generated.
- **Proved**: `InRange`, `Permitted` (`Link.lean`) and, pure, the model's verdict at the
  set-up's state (`Model.lean`'s `setupSt`, `granted_setupSt_iff`) and the bad token's shape
  (`ClientAuth.lean`); restated in `Results.lean`, collection `etc/tcb-collections/authkv.txt`.
- **Stated, not proved**: `Main`'s triple (`Spec/.../authkv/Main.lean`; the proof a `sorry`, +1
  to the baseline), with watchkv's premises for the server's start.
- **Found**: `ctxBound` must name the context's token (a bad principal's request was bound to
  "some issued token"); the issued tokens' shape and one user per token are needed facts (all
  three done in E2c);
  D29's refusal-freedom is false of an auth-enabled member (the bad principal's writes are
  refused with a refusal and resent by the client). Each is in the decision, with the client's
  auth contract C1-C4.
- **E2f (2026-10-26)**: the checks proved and linked (`keyOf`, `refused`, `Principals`, `Writer`,
  `LastIn`, `CheckHistory`, `checkKVs`, `checkTxnReads`); the contract C1-C4 over the contexts'
  metadata (`ClientAuth.lean`, `grpc/metadata/Outgoing.lean`; C3 the trust-boundary spec
  `metadata.AppendToOutgoingContext`, +1 axiom), `reqCtx` proved, `badCtx_unbound`. Left:
  `SetUp` (the client's `Auth` field and the server's Auth service unspecified), `Work`, `Main`
  (the server in the mode `on`), and that the timeout context carries no outgoing token
  (`notes/decisions.md`, "E2f of the auth plan").

## The watch shapes (A4) (2026-10-24, branch `auth-a4`, worktree `/shared/etcd-grove-a4`)

The auth plan's A4 (`notes/auth-plan.md`; `notes/decisions.md`, "A4 of the auth plan").

- **The statement**: a created, not canceled, control response's watcher (`v3rpc.ctrlWatcher`,
  in the stream specification `watchDn`) carries `v3rpc.watchAuthed γ c`: in some mode the
  store's owner tag names (`auth.modeTag γ.tag M`; the server's, `watchSrvOk`), the class of the
  request's read for some principal (`apply.watchClass M info c.key c.rangeEnd`, the key
  normalized -- empty is `"\x00"` -- and the range end as the request gave it, the check's
  arguments) and the request's shape (`auth.reqShape`). `recvLoop` keeps `isWatchPermitted`'s
  class (A1's) and builds it at the registration.
- **The bridge to mvcc's range** (`v3rpc/WatchClass.lean`): `createRangeOk_inRange`, every key
  the registered `mvcc.WatchRange` covers is in the model's interval of the check, for a point,
  a proper range, `"\x00"` (`WithFromKey`: the rewritten end `[]`, or `none` in the model) and the
  empty key; `watch_permitted_covers`; `ctrlWatcher_authorized`, restated as `Results.lean`'s
  `watch_registered_authorized`: in `on γa`, a recorded state at which auth was disabled, or the
  principal a root user, or one whose READ permissions cover every covered key. GHSA-xg4h-6gfc-h4m8
  (the check after the rewrite of `"\x00"` to `[]byte{}`, a point check for an open-ended watch) is
  what this lemma excludes at the pinned revision.
- **The mode's name**: the stream specification (`watchDn γs γ cid mid j m`) has no auth mode in
  scope and its arity is fixed by the client's proofs and the examples; the mode is recorded
  under a ghost name of the watchable store's names (`mvcc.WsNames.tag`, the owner's tag:
  `newWatchableStore`/`mvcc.New` take it as `γtag`, of no meaning to mvcc), tagged by
  `server_kv_watchable_of` with the server's mode (`.off` in `NewServer`), exported by
  `srvWatchBuilt`/`srvWatchReaders` and held by `watchSrvOk`.
- **Progress/cancel requests** register nothing (`ctrlWatcher` is `True` of them); `Fragment` and
  the filters change no class. The principal is per create request (`AuthInfoFromCtx` of the
  stream's context, S5's binding): a watcher registered under a token later revoked keeps
  delivering, as etcd documents.
- Trust base unchanged; no closed theorem's statement changed (the examples run in `off`).

## The API layer's auth guards (A2) (2026-10-23, branch `auth-a2`, worktree `/shared/etcd-grove-a2`)

The auth plan's A2 (`notes/auth-plan.md`; `notes/decisions.md`, "A2 of the auth plan").

- **Translated** (`etc/goose.py --project etcd`; `v3rpc.toml`, `etcdserver.toml`):
  `v3rpc/auth.go`'s `AuthAdmin.isPermitted` and `AuthAdmin.requireAuthInfo` with their promotions
  through `authMaintenanceServer`, the eight `authMaintenanceServer` wrappers (`maintenance.go`),
  the server's `checkMembershipOperationPermission`, `RemoveMember` and `MemberList`
  (`server.go`); the inner operations (`maintenanceServer`'s methods, `mayRemoveMember`,
  `configure`) stay names only; `etcdserverpb.MemberListRequest` as data (`etcdserverpb.toml`:
  the spec names its `Linearizable` field, and a field of an axiomatized message reaches the
  message's `sorry` instances). Not `AddMember`/`UpdateMember`/`promoteMember`: they call
  `encoding/json.Marshal`, which Perennial has no model of (the translation does not compile).
- **Proved** (17 functions, linked in the server's and `v3rpc`'s `Link.lean`): the guards
  `EtcdServer.requireAuthInfo`, `EtcdServer.checkMembershipOperationPermission`,
  `AuthAdmin.isPermitted`, `AuthAdmin.requireAuthInfo` and the two promotions, with the outcomes
  `authedOut`/`adminOut` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/AuthGuard.lean`: on `nil`
  the token `authedRes`/`adminRes` for the request's auth info, in the mode `on γa` a recorded
  state that passes; `authedOut` never an error with auth off, and auth enabled at a recorded
  state on an error); the guarded entry points `kvServer.Compact`,
  `authMaintenanceServer.{Defragment, Snapshot, Hash, HashKV, Alarm, Status, MoveLeader,
  Downgrade}`, `EtcdServer.RemoveMember`, `EtcdServer.MemberList`, each over its inner
  operation's triple as a contract whose precondition carries the token
  (`v3rpc/InvAuthAdmin.lean`: `guardedOk2`, `guardedSnapOk`, `compactOk`; `AuthGuard.lean`:
  `configureRemoveOk`; `MemberList` over the read loop's `isReadNotify` and
  `RaftCluster.Members`): the inner operation runs only after a passing check, and with auth off
  always (`guardOut`: the inner answer, or `nil` and an error with the caller's resource
  untouched).
- **A premise** (`srvAdminNilOk s E`, `adminNilOk`): `IsAdminPermitted(nil)`. The admin guards
  pass `AuthInfoFromCtx`'s `nil` answer (no token) to it; `apply.isAuthStore`'s clause and the
  store's spec take a non-`nil` auth info. Until the store's spec covers `nil` (track S), the
  admin guards' specs take the clause as a premise (decisions). `kvServer.Compact`'s spec takes
  the `aa` field as a premise (`kvServerIs` does not record it; `NewKVServer`'s statement is
  closed).
- **Not done**: the member operations above and the `ClusterServer` wrappers; the lease entry
  points (`EtcdServer.LeaseGrant`/`LeaseRevoke` go through `raftRequest`, whose `reqPropOk` has
  no lease request; the gRPC lease handlers' specs are closed over the server's contract);
  `checkLeaseTimeToLive`/`checkLeaseLeases`/`checkLeaseRenew` (a lessor with a key model). No Go
  findings.
- **Trust base**: unchanged (`etc/tcb-baseline.txt`; the `server` and `v3rpc` collections gain
  roots, no axiom). `etc/gen-link.py --server`/`--v3rpc` regenerated.

## The auth backend's read side (S1) (2026-10-23, branch `auth-s1`, worktree `/shared/etcd-grove-s1`)

The auth plan's S1 (`notes/auth-plan.md`; `notes/decisions.md`, "S1 of the auth plan").

- **Translated**: `authpb` as data (`Code/go_etcd_io/etcd/api/v3/authpb.toml`, as `raftpb`'s:
  the messages' types and getters, `Permission_Type.Enum`; the protobuf plumbing and the enum's
  name maps names only); schema's `auth.go`, `auth_users.go`, `auth_roles.go` with bodies, the
  auth buckets, their names, the two key names and `authEnabled`/`authDisabled` as package
  variables (`schemaInit` gains seven conjuncts, appended; `etc/gen-init.py`'s schema entry
  extended; the cache's `Base.lean` declares `protoreflect`'s package-init instance before
  `authpb`'s).
- **Proved** (13 functions, `Spec/Proof/go_etcd_io/etcd/server/v3/storage/schema/`, linked in
  the server's `Link.lean`): `unsafeReadAuthEnabled`, `unsafeReadAuthRevision`, `unsafeGetUser`,
  `unsafeGetRole`; `authReadTx.{UnsafeReadAuthEnabled, UnsafeReadAuthRevision, UnsafeGetUser,
  UnsafeGetRole, RLock, RUnlock}`; `authBackend.{ReadTx, GetUser, GetRole}` -- over the contracts
  of `Proof/go_etcd_io/etcd/server/v3/etcdserver/InvAuthBackend.lean`: `authReader r H D` (an
  `UnsafeReader` whose point reads of the three buckets are the snapshot `D : AuthData`'s under
  the token `H`), `authRTx rt R Held` (a `ReadTx`: `RLock` gives a well-formed snapshot's token
  with its reader, `RUnlock` takes it back), `authBE bi R Held` (a `Backend`); their posts over
  `D` (`enabledOf`, `revisionOf`, `userOutD`, `roleOutD`), `authWf D` the premise (every user and
  role value an encoding, the revision 8 bytes).
- **The records** (`Proof/go_etcd_io/etcd/server/v3/auth/Buckets.lean`): `UserRec`, `RoleRec`,
  `PermW` (`permOfWire`: an unknown type grants nothing), `userEncode`/`roleEncode` opaque,
  `ownUser`/`ownRole` (the message owned, its byte fields read-only slices), `userOut`/`roleOut`
  (what the reads return of a state), `authSnap M st` (a read transaction's state in the mode).
  **`authBucketsAre st D`** (`InvAuthBackend.lean`): the buckets hold the state (`userOutD_are`,
  `roleOutD_are`).
- **The store's contract** (`auth/InvAuth.lean`): `authReadTxOk tx R M` -- `RLock` gives the token
  `Hs st` of a state `st` of the mode (`authSnap`), the reads under it are the state's
  (`authTxReads`: `userOut`, `roleOut`, the flag, the revision), `RUnlock` gives `R` back;
  `authBackendOk`, `beP`, `authInv`, `beRd`, `authRd`, `authReadTxLocked` take `M`; the 13
  request-side specs quantify over `M` (their proofs drop the new facts), the derivations
  `isAuthStore_of_authInv`, `isReqAuth_of_authInv`, `authRevision_of_authInv` are for any `M`.
- **Trust base**: +2 axioms, `proto.UnmarshalUser.wp_proof` and `proto.UnmarshalRole.wp_proof`
  (`Spec/google_golang_org/protobuf/proto/Unmarshal{User,Role}.lean`, the pattern of the
  `mvccpb.KeyValue` one): 540 axioms, 0 sorries; the `server` collection. No closed theorem
  changed (nothing produces `authInv` yet: `NewAuthStore` is an axiom over the derived
  contracts in `off`).
- **Not done**: `unsafeGetAllUsers`/`GetAllUsers` (`backend.UnsafeForEach` has no spec);
  `unsafeGetAllRoles` through a read transaction (it panics: `issues/etcd-auth-readtx-
  getallroles-panics.md`, the finding of this stage); the batch-transaction methods and
  `CreateAuthBuckets`/`ForceCommit` (the write side, S4); the derivation of `authReadTxOk` from
  schema's proofs with the link of the history's latest state to the tracked buckets (S4).
- **A tactic finding**: `wp_apply` of a Lean spec at a deferred call admits silently
  (`notes/perennial-changes.md`, "`wp_apply`'s frame list can admit a goal silently", the second
  instance); `wp_bind` + `iapply` works.

## The permission cache (S2) (2026-10-23, branch `auth-s2`, worktree `/shared/etcd-grove-s2`)

The auth plan's S2 (`notes/auth-plan.md`; `notes/decisions.md`, "S2 of the auth plan").

- **The tree's queries, pure** (`Proof/go_etcd_io/etcd/pkg/v3/adt/Contains.lean`): `inIvl`,
  `stab_point_iff` (`Intersects` of `[k, k ++ "\x00")` is membership), `containsRes` (the loop of
  `Contains`) and `containsRes_iff` (the scan is the coverage of the query, for a query whose begin
  is below its end, over entries in the tree's order; no premise on the entries).
- **The bytes-affine tree** (`adt/BytesIvl.lean`): `ownIvtB t L dq`, the string-affine `ownIvt`
  with each key a read-only slice; proved: `ownIvtB_of_empty`, `ownIvtB_persist`, `ownIvtB_sorted`.
  **Axioms** (the trust boundary; `etc/tcb-baseline.txt`): `intervalTree.wp_Insert_bytes`,
  `wp_Intersects_bytes`, `wp_Contains_bytes`, stated as the string-affine specs and `containsRes`;
  removed by S2b (the tree's proof over a comparator: about 130 node unfoldings and 25 `Compare`
  calls of 8,200 lines, and the pure model's uses of `affCmp_eq_zero_iff`). `Contains` for
  string-affine keys is not proved either (`Visit`'s visitors never stop).
  `BytesAffineComparable.Compare` proved (`affCmp` on the contents, through `bytes.wp_Compare`).
- **The cache** (`auth/InvAuth.lean`, `auth/PermTree.lean`): `permsAt p Lr Lw` (the entry's two
  trees, read-only), `cacheOk M Mp` (in `on γa`: one recorded state, its users the map's keys,
  each entry's lists the user's permissions' intervals as multisets, `cacheEntryIs`/`ivlsOf`/
  `permIvl`; else the entries), `cacheP st M q`, `cacheVerdict M user k e pt b`
  (`isRangeOpPermitted`'s: in `on γa` a recorded state whose user's permissions of the type cover
  the point/range iff the check passed, for a non-empty key and an empty, open-ended or proper
  range, under `permKeysOk`; a missing user the refusal). The bridge `inIvl_permIvl`,
  `coversPoint_iff`, `coversRange_iff` (a non-empty key: the affine `""` is the top, the model's
  the least key). `authReaderOk ti Hs` (the `UnsafeAuthReader`'s reads, with `UnsafeGetAllUsers`)
  split out of `authTxReads`.
- **Proved** (`Spec/Proof/go_etcd_io/etcd/server/v3/auth/`, the server's `Link.lean`):
  `checkKeyPoint`, `checkKeyInterval`, `isOpenEnded` (restated), `isRangeOpPermitted` (the
  verdict), `getMergedPerms` (nil iff no such user, else `permsAt` with `cacheEntryIs`),
  `refreshRangePermCache` (the map rebuilt under the write lock, `cacheOk` of the transaction's
  state), `isValidPermissionRange` (`rangeValid`); `isOpPermitted`/`IsAdminPermitted` adapted
  (the verdict dropped: S3's). New model premises: `permKeysOk`, `permsFit`, `rangeValid`
  (`Model.lean`); `ownPermW`'s key fits a slice with room for one byte (`Buckets.lean`).
- **Not done**: S2b (above); schema's `unsafeGetAllUsers` (no `backend.UnsafeForEach` spec; it
  does not panic on a read transaction, unlike `UnsafeGetAllRoles`); `isOpPermitted` returning
  `permVerdict` (S3).

## The principal through the apply chain (A3, the apply layer) (2026-10-24, branch `auth-a3`, worktree `/shared/etcd-grove-a3`)

A1's follow-up and the apply part of the auth plan's A3 (`notes/auth-plan.md`;
`notes/decisions.md`, "A3 of the auth plan, the apply layer").

- **The model** (`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/{Chain, AuthClass, InvUber}.lean`):
  `chainRes c a info` (the outermost auth layer's `authInfo` holds the principal `info`; the inner
  chain's resources at any, `chainResAny`); `authInfoIdle p` (the mutex holds the zero
  `AuthInfo`); `principalOf rq` (the header's `Username`/`AuthRevision`, else zero); `reqClass`
  (the request's KV class from A1's `putClass`/`deleteClass`/`rangeClass`/`txnClass`),
  `chainClass M info c rq oc` (each wrapper: if it did not reject, the rest; the auth layer: the
  class), `authPassed`, `chainClass_alarm`; `adminPass M c rq` (`Apply`'s admin check passed for
  `principalOf rq`); `applyAuthRes` (the uber-applier's and the package's `Apply`); `userGetClass`.
  Every pre/post of `applierTriples` takes `info`; `mPost` returns the resources at any principal
  (`UserGet`/`RoleGet` reset the field when they reject).
- **Proved** (the apply package's 70-odd method and constructor proofs rethreaded; no new spec
  file, `Link.lean` unchanged): the KV posts carry the class through every layer
  (`auth_pass_kvPostF`, the dispatch proof's `fin_kv`/`fin_same`); `authApplierV3.Apply` hands
  the `applyFunc` the resources at `principalOf rq` (the header's fields written into the zero
  field, or none) and states `adminPass`; `uberApplier.dispatch`'s post has `∀ _ : v3 = true,
  chainClass …`, `uberApplier.Apply`'s and `apply.Apply`'s `applyAuthRes`;
  `authApplierV3.Range`/`DeleteRange` derive their class from the checks' verdicts
  (`rangeClass_of_verdict`, `deleteClass_of_verdicts`); `authApplierV3.UserGet` says a `nil` error
  is an admin's or the user's own request; `Results.lean`'s `chain_put`/`chain_deleteRange`/
  `chain_range`/`chain_txn` restate the class for the uber-applier's chains.
- **Not done**: `RoleGet`'s has-role case (`HasRole` has no model), `LeaseRevoke`'s keys (the
  lessor's key model), the class through the generic `respMethods` triple (`UserGet` at the
  method level only), the server-level statement in `applyEntryNormal`/`entryStep` (E). No Go
  findings.
- **Trust base**: unchanged (`etc/tcb-report.py --check`); no closed theorem's statement changes.
## The Auth service at the API layer (A3, the API layer) (2026-10-24, branch `auth-a3b`, worktree `/shared/etcd-grove-a3b`)

The API-layer part of the auth plan's A3 (`notes/auth-plan.md`; `notes/decisions.md`, "A3 of the
auth plan, the API layer").

- **The vocabulary** (`Proof/go_etcd_io/etcd/server/v3/etcdserver/AuthEntry.lean`): the requests
  `irrAuthEnable`, ..., `irrRoleGet name`, `irrAuthenticate am` (`apply.irrEmpty` with one
  field); `authRaftOk s ctx rq T P Q`, `raftRequest` on the request `rq` as a contract (its spec's
  `reqPropOk` admits no auth request), answering a response of the type `*T` or an error the apply
  package's facts describe; `authEntryOut`. The gRPC side
  (`.../api/v3rpc/InvAuthServer.lean`): `authServerIs p s`, `authInnerOk s m ctx r P Q`,
  `authWrapOut`.
- **Proved**: the seventeen `AuthServer` wrappers (`v3rpc/AuthServer__{AuthEnable, ...,
  RoleDelete}.lean`: the server's method, then `togRPCError`), `NewAuthServer` with its object;
  fourteen entry points (`etcdserver/EtcdServer__{AuthEnable, AuthDisable, AuthStatus, UserDelete,
  UserGrantRole, UserGet, UserList, UserRevokeRole, RoleAdd, RoleGrantPermission, RoleGet,
  RoleList, RoleRevokePermission, RoleDelete}.lean`: the request built with the one field,
  `raftRequest` on it, the response asserted to its type). The admin check of every one of them
  is the apply layer's (`apply.adminPass` for the header's principal, the apply part above).
- **Not proved**: `Authenticate` (translated; `auth.ErrAuthNotEnabled` is not in the auth
  package's fact `authInit`); `UserAdd`, `UserChangePassword` (names only: translating them
  imports bcrypt and base64, whose initializer axioms would reach every closed theorem, and
  `base64.StdEncoding` has no fact). `UserChangePassword` of oneself is not in the pinned
  code (`needAdminPermission`).
- **Not started**: Lock and Election (`v3lock`, `v3election` over the client's `concurrency`
  package, whose proofs exist; the in-process client's premises are the question).
- **Translation**: fifteen `EtcdServer` Auth methods (not `UserAdd`, `UserChangePassword`) and
  the seventeen `AuthServer` wrappers with bodies; `AuthenticateRequest`,
  `AuthUserChangePasswordRequest` as data.
- **Trust base**: unchanged (`etc/tcb-report.py --check`); no closed theorem's statement changes.

## The checks compute the verdicts (S3) (2026-10-24, branch `auth-s3`, worktree `/shared/etcd-grove-s3`)

The auth plan's S3 (`notes/auth-plan.md`; `notes/decisions.md`, "S3 of the auth plan").

- **The verdict's shape corrected** (`auth/Model.lean`): A0's `permVerdict` promised one recorded
  state at which `permitted` (with the revision conjunct) held on a pass and one at which it failed
  on a refusal; neither is true of `isOpPermitted`, which reads the flag, the revision, the user and
  the cache under four locks (an admin change between the revision read and the user read defeats
  the first; a missing user is read at another state than the flag for the second). Now `permitted
  st ai key rangeEnd op := st.enabled = false ∨ granted st ai key rangeEnd op` (no revision), and
  the `on γa` verdict is: a state that permitted and a state whose revision admitted the token (or
  at which auth was disabled) on a pass, a view of the four states read (`AuthView`, `recordedV`)
  in which the check refuses (`refusedV`) on a refusal; `adminVerdict`'s refusal names the flag's
  and the user's states (`adminRefused`). `reqShape` (a non-empty key; a point, an open-ended or a
  proper range: what the cache decides) is a premise inside `granted`/`refusedV`. `authStateAt`/
  `authHist` carry `permKeysOk`. A1's `classOk` and A2's `adminRes` consume the unchanged first
  conjunct.
- **The invariant** (`auth/InvAuth.lean`): `enabledP st M q` and `revInv st M` hold the mode's
  verdict beside the flag and the atomic; `enabledRd st M`, `authRd`, `authInv` thread the mode;
  `authInfoAt a dq ai` (`Option AuthInfo`: `nil` or the message).
- **The specs** (`Spec/.../auth/`): `isOpPermitted` for an `AuthInfo` whose fields are the
  arguments, returning `permVerdict M info k e (permOp pt) err`; the three `Is*Permitted`
  `permVerdict` with their type; `IsAdminPermitted` over `authInfoAt` returning `adminVerdict M ai
  err`; `IsAuthEnabled` `enabledVerdict`, `Revision` `revisionVerdict`; `hasRootRole`'s axiom
  restated (a sorted-roles message, `decide (isRoot ur.roles)`, the message kept). Proved by
  `auth/VerdictLemmas.lean` (one lemma per branch of the Go code, for every mode).
- **The contract** (`apply/Contracts.lean`, `apply/AuthDerive.lean`, `etcdserver/AuthGuard.lean`):
  `isAuthStore` gains `IsAdminPermitted(nil)` as its last clause (A2's premise `adminNilOk`/
  `srvAdminNilOk` is derivable: `adminNilOk_of_isAuthStore`, `srvAdminNilOk_of_srvAuthAt`;
  dropping it from the 12 guarded entry points' specs is a mechanical follow-up);
  `isAuthStore_of_authInv` derives the contract in the store's own mode (was `.any`).
- **Trust base unchanged** (618 axioms; `hasRootRole`'s statement changed); no closed theorem's
  statement changes (nothing produces `authInv` yet).
- **Not done**: `hasRootRole` translated (needs a Perennial spec of `sort.SearchStrings`);
  `AuthInfoFromCtx`'s token binding (S5); the premise's removal from A2's specs; S4 produces
  `authInv` in `on γa`.
## Kubernetes' etcd3 storage backend: phase 4's unary methods proved (2026-10-22, branch `k8s-etcd3`)

**2026-10-23: merged into `lean`.** The merge ported the work to lean's changes: the driver's
`Main` starts its member through the shared start (`common.StartServer`, `common.Serve`, D33; a
write sent at most once because the member is refusal-free, D29, so `kubernetes.New`'s spec no
longer gives a one-attempt fact), the kubernetes client's proofs read `clientErr`/`statusErrOk`
out of D37's `kvErr` and use `ClientPutGet.lean`'s lemmas (D35), linkv's modules come from
linkvtxn (D34), and the etcd pin is `goose-lean-getproph2` (`bc9c3868c`). `k8s_etcd3_safe` and its
four `sorry`s unchanged; D37 discharges the sentinel half of `clientErr_other` only (plan, item 5).

**2026-10-23: the driver's closed theorem** (stage 6g of `notes/k8s-etcd3-plan.md`).
`k8s_etcd3_safe` (`Proof/github_com/mit_pdos/etcd_grove/examples/k8s/etcd3/Results.lean`): one
in-process member, the kubernetes client, the seeded store, the etcd3 store over it and porcupine's
check of `Create`/`Get`/`Delete`/`GuaranteedUpdate` traffic against the driver's model never panic
or get stuck, and return `Ok` or `Unknown`. Its hypotheses are linkvtxn's at the driver's
configuration, the Kubernetes packages' semantics assumptions and `objTyOk` (a method-set fact).
It rests on four `sorry`s: `revRoom` (the revision bound, D30n), `clientErr_other` and
`client_ctx_field` (from the client proof's owner: items 5 and 6 of the plan), and `kvIs_ne_null`
(item 3). **2026-10-26: `clientErr_other` proved** (D37b in `notes/decisions.md`): the client's
error is no sentinel (D37's `errCellOk`, carried by the kubernetes client's and the store's error
cases, against the sentinels' message cells in the driver's package fact), a pointer if an
`*errorString` (`errCellOk_ptr`), and no `*StorageError` (a leaf, and `*StorageError` has
`Unwrap`: the new method-set premise `storageErrTyOk` of `k8s_etcd3_safe`); three `sorry`s left. The trust base adds the trust-boundary axioms of the names-only functions on the
initialization and constructor paths (`etc/tcb-collections/k8setcd3.txt`); Perennial limitations
found: `≤u` without a transitive instance, embedded interfaces' type sets, `os.Getenv`/
`strconv.ParseBool` (`notes/perennial-changes.md`).

`notes/k8s-etcd3-plan.md` (decisions D30a-l; D30h-j and D30l proposed). Branch `k8s-etcd3`: `lean` with the
translation survey `k8s-etcd3-goose` merged; merged into `lean` 2026-10-23, the etcd pin moved
to the fork's `goose-lean-getproph2` (`bc9c3868c`: `goose-lean`'s `188113160` with the prophetic
`kubernetes.Client.Get`).

- **A finding**: `correctness.Model` rejects the store's intended rewrite of non-canonical or stale
  data on a no-op update (`nonissues/k8s-correctness-model-noop-rewrite.md`, Go reproduction). D30g
  (decided): the generic specs use a model with a canonical bit per item; the driver keeps its
  non-canonical codec and checks against a fixed copy of the Model in `examples/k8s/etcd3/`.
- **The model** (`Proof/k8s_io/apiserver/pkg/storage/etcd3/Model.lean`, sorry-free): `create`,
  `delete`, `update`, `get` over linkv's abstraction (D30i), `correctness.Model`'s update on
  canonical states; the store's transactions move it as the model (`absK_create`, `absK_delete`,
  `absK_update`), keeping the store's states (`KWf_put`, `KWf_del`).
- **The object contract** (`Contract.lean`, D30k): the codec, versioner, transformer and decoder
  as a premise (`contractOk`), the WPs of the exact calls the store makes (`runtime.Encode(codec,
  obj)` among them), errors with an `Error()`.
- **The kubernetes client** (`Spec`/`Proof/go_etcd_io/etcd/client/v3/kubernetes/`, linked):
  `Get`, `OptimisticPut`, `OptimisticDelete` over linkvtxn's failover calls (`Calls.lean` now
  needs only the client's and v3rpc's assumptions). Their errors are the client's (`clientErr`,
  `statusErrOk`: the failover lemmas `client_*_any` and `txn_Commit_st` now keep them). One
  `sorry`, `kvIs_ne_null`: a response's key-value pointer is not `nil`, which `txn.kvIs` does not
  state (the plan's request 3 to the client proof). `Count` not done.
- **The store** (`Proof/k8s_io/apiserver/pkg/storage/etcd3/`, linked by `etc/gen-link.py
  --k8s-etcd3`; collection `etc/tcb-collections/k8s.txt`):
  - `store.Get`: a linearizable read (the caller's persistent read update at each member, whose
    state is the store's): the model's `get` at the state it fired at (`respIs`: the object at
    its mod revision, the zero object, "not found"), or the client's error.
  - `store.Create`: a write fired at most once (`k8sAu1`, D30h's one-shot part: the caller's
    relational update, whose next state the store chooses; `k8sAu1_kvAu1` turns it into the
    client's for the transaction it sends, by `stepOk_create`): the model's `create` at the state
    it fired at (the object at the new revision, or "key exists", `create_out`), or an error.
  - Helpers: `prepareKey`, `storage.PrepareKey` (against `prepareKeyM`), `getTypeName`,
    `txnError`, `validateMinimumResourceVersion` (no minimum), the storage error constructors.
  - Restrictions for now: a valid key, no minimum resource version on `Get`, an input object
    without a resource version on `Create`, `ttl = 0`.
- **Trust base added**: trust-boundary axioms for the names-only calls of the unary paths
  (tracing `Start`/`AddEvent`/`End`, `audit.GetAuditIDTruncated`, the store's metrics,
  `strings.HasSuffix`/`Contains`, `reflect.TypeOf`); the package facts in
  `Proof/k8s_io/apiserver/pkg/storage/etcd3/Base.lean` (`True`, but the metrics package's
  `ErrTransactionConflict`).

- **`store.Delete`** (linked; D30l: the caller's persistent read-or-write update `k8sAuRW` with
  a write token `W`): its outcome is the model's `delete` (`delOut`): at the state the write fired
  at, the deleted object at the new revision; or at the read a read-like answer came from ("not
  found", `validateDeletion`'s error, nothing changed, `W` back); or the client's error. The
  pieces, each proved and linked: `stateFromEtcdResponse` (the store's reading of a key-value into
  a fresh object of the store's type, through `reflect`), `getCurrentState` (a persistent closure,
  `getStateOk`), `refreshOnError` (a current state), `deleteOnce` (`OptimisticDelete` from the
  caller's updates, `k8sAusRW_kvAu1`; a key-value at the read mod revision has the read value by
  the caller's history, `kvSeen_same`, D30j; success is the model's `delete`, `delete_at`; a
  conflict leaves etcd's state as it was, `del_cases`), `conditionalDelete` (the retry loop).
  Restrictions for now: a valid key, no preconditions, no cached object, no unsafe deletion of a
  malformed object (`opts.ExpectTransformOrDecodeError` false); `validateDeletion` is the caller's
  callback answering a function of the object (`validateOk`).
- **`store.GuaranteedUpdate`** (linked; D30l's update with the model's `update`): its outcome is
  the model's `update` with the canonical bit (`updOut`): the write at the state it fired at
  (`destination` the result at the new revision); a read-like answer at a read (`tryUpdate`'s
  error, "not found", or the no-op of an unchanged canonical object: the store's
  `!stale && bytes.Equal(data, origState.data)` is the model's test, `update_skip` by
  `noop_iff`); or an error (the client's, the codec's, the transformer's). `tryUpdate` is the
  caller's callback answering a function of the object and its revision (`tryUpdateOk`,
  persistent: it runs at each retry, D30h's "repeatable spec"). The pieces: `updateState`,
  `updateOnce` (as `deleteOnce`, by `put_cases`/`update_at`/`updStepOk`),
  `storage.Preconditions.Check` on `nil`; `refreshOnError` now on `ownStateX` (the state without
  its object, which `tryUpdate` took). Restrictions for now: a valid key, `ignoreNotFound` false,
  no preconditions, no cached object, no TTL.
- **The caller's updates, reworked for the driver's linearization points (D30n, 2026-10-23)**:
  `k8sAuRW` (`Updates.lean`) no longer has a read postcondition `Q` and a write token returned at
  reads: it fires as a plain read any number of times, and once as the linearization point, which
  hands the caller's timeless token `W` (the model's `step` must hold there: the write, or, at a
  read, a state where the step is the identity, `stepHand`). The first read goes through a call
  invariant (`FirstRead.lean`, `rwInv`): `Client.Get` is now prophetic (the etcd fork's branch
  `goose-lean-getproph`, `942601555`, off the pinned `2aed163b1`: `Get` resolves a prophecy of the
  response's revision and the key's mod revision, so its spec's single read update fires at the
  state with that pair), and `rwInv_after` gives the caller's result at a state with the answer's
  item and revision (`update_local`/`delete_local`) or `W` back. `deleteOnce`/`updateOnce` hand the
  result at a conflict whose state is the identity; `conditionalDelete`/`GuaranteedUpdate` carry it
  in their loops. The outcome predicates (`delOut`, `updOut`) are two cases: the client's error, or
  the caller's result at a state with the model's answer. All proved and linked; the trust base is
  unchanged.
- **The driver's linearization (stage 6f, 2026-10-23)**: `examples/k8s/etcd3`'s `Apply` proved
  logically atomic against the driver's model (`k8setcd3S g0`) in `lintest`'s `applySpec` form:
  the invariant (`Proof/.../k8setcd3/Inv.lean`), the updates and commits (`InvSteps.lean`),
  `errOut`, `call`, `Apply`. Two marked `sorry`s (D30n): etcd's revisions do not run out
  (`revRoom`), a client error is neither a `*StorageError` nor the driver's sentinels
  (`clientErr_other`). The store's `Get` is now prophetic (a read update per prophesied pair) and
  the caller's write updates report `KvNext` (`Updates.lean`); the store's history authority is
  `History.lean`. Not yet linked: 6e and 6g remain.
- The contract now names the objects' Go type (`ObjSpec.objTy`: a non-nil pointer to it,
  `objAt_ptr`; `reflect.New`'s allocation is the zero object, `newObj`; a `runtime.Object` and not
  a `runtime.Unstructured`, `tyOk` in `contractOk`).
- `reflect`'s reasoning principles, as axioms for now (the user's choice, 2026-10-22; a trusted
  model with proved principles later, in Perennial): `Proof/reflect/Values.lean` (`reflect.Value`'s
  typed points-to, `reflElem`/`reflPtr`/`reflType`/`reflNew`) and the specs of `reflect.New`,
  `Value.Addr`/`Type`/`Interface`, `conversion.EnforcePtr` (`notes/perennial-changes.md`); linked
  by `Delete`.
- More trust base: `klog.V`/`Verbose.Infof` (axioms, now linked); `util/feature`'s package fact
  (`featureInit` in `Base.lean`: `DefaultFeatureGate` holds a gate whose `Enabled` answers some
  `bool`); `features.AllowUnsafeMalformedObjectDeletion` is not a panic value
  (`Proof/k8s_io/apiserver/pkg/features/Values.lean`, `notes/perennial-changes.md`).

Next: the driver (phase 6, unary traffic first), with the restrictions above lifted as its
traffic needs; `Get`'s minimum resource version, preconditions, cached objects,
`ignoreNotFound` on updates.
## The examples' clients configured as in practice: request timeouts (2026-10-23, branch `client-timeouts`, worktree `/shared/etcd-grove-ct`)

`notes/client-timeouts-plan.md` (T0, T1 and T2's gates done; T3 waits on Perennial),
`notes/decisions.md` D-T1..D-T5. The etcd examples' clients made every call with
`context.Background()` and set no `DialTimeout`; keepalive was linkv3p's alone. Now:

- **The configuration** (`examples/lib/etcdstart/common.go`): etcdctl's defaults, `DialTimeout` 2s,
  `RequestTimeout` 5s, `KeepAliveTime` 2s (grpc's 10s floor applies), `KeepAliveTimeout` 6s;
  `common.NewClients(eps, lg)` (`NewClient(addr, lg)` is `NewClients({addr}, lg)`); linkv3p's
  `newClient` (10s / 2s) is gone. Every member's `common.Serve` passes embed's keepalive policy
  (`MinTime` 5s), as linkv3p's `startMember` did.
- **Every unary call** in `ctx, cancel := context.WithTimeout(context.Background(),
  common.RequestTimeout)`, `cancel()` after the call (client/v3's documented form): putget's and
  putget3's Put and Get, `common.Writer`, linkv3p's `writer`, linkvtxn's five `call*`. Watches keep
  `WithCancel`.
- **The proofs.** One lemma, `client.wp_WithTimeout_bg`
  (`Proof/go_etcd_io/etcd/client/v3/TimeoutCtx.lean`), over the read loop's trust-boundary axiom
  `context.WithTimeoutBackground` and `context.ErrAny`: the context is `ctxOk` and `ctxErrClient`
  (`ctxErrClientAllW_of`'s argument, under `ContextReadErrs` and `ContextErrsClient`), `cancel`
  callable. Each call site applies it, calls at the new context, and `cancel`'s triple; every
  spec on the call chains takes the two classes. `common.NewClients` is linkv3p's `newClient`
  spec and proof moved (`clientCfgOk` leaves `DialTimeout` free, keepalive by `kaOpts`).
- **Statements.** The conclusions of the closed theorems are unchanged; `etcd_putget_safe`,
  `etcd_putget3_safe`, `etcd_txnlin_safe` and `etcd_partition_safe` take `ContextErrsClient` (the watch theorems
  did), since a timed-out call's error now flows through the client.
- **Trust base.** No new axiom (the baseline stays at 539); `grpc.KeepaliveEnforcementPolicy.wp_proof` enters the
  `putget`, `putget3`, `linkvtxn`, `watchkv` and `cachekv` collections (+1 each).
- **The Go tests.** All pass (`go test` of every example, linkv3p with `-race`). linkv3p's
  `TestFailover` rewritten: the blackholed member's calls fail at 5s, 10s and 15s (request
  timeouts, reads too: the client never retries past the caller's deadline) until the keepalive
  close at 16s fails the calls in flight; then failover and the return. `cutRun` accepts a read
  that failed at its request timeout and no other read failure; `TestWatchFailover`'s blackholes
  are 18s (past the 16s close). `TestFailover` takes about two minutes (12000 operations per
  worker).
- **T3 (branch `with-timeout-bg`, the same day).** Perennial `c25bef57e` (branch
  `with-timeout-background`): `wp_WithDeadlineCause_Background_of`, `wp_WithDeadline_Background_of`,
  `wp_WithTimeout_Background_of` (`Proof/context/WithDeadlineBackground.lean`: the no-deadline
  branch of `WithDeadlineCause`'s proof over `Background()`'s facts), exposed in its `Results`;
  `propagateCancel`'s spec takes any child for a `Background()` parent (Go never looks at the
  child when the parent's `Done()` is `nil`; a `*timerCtx` registers itself). The pin moved to
  it; `context.WithTimeoutBackground.wp_proof` is a theorem over `wp_WithTimeout_Background`
  (its spec unchanged, so no Link changed): 538 axioms, one fewer in `read`, `server` and the
  six etcd examples' collections.

## The examples' shared code: `examples/lib/etcdstart` (2026-10-22, branch `examples-common`)

`notes/decisions.md` D33. A Go package of this repository, `examples/lib/etcdstart` (a package of the
examples' module `examples/go.mod`, its own module until branch `examples-module`; project `common`
of `etc/goose.py`), holds what the
etcd examples each had a copy of, with what differed (names, ports, the cluster's map and token, the
keys, the panic messages' prefix) as parameters; its proofs are `Proof/.../examples/common/` (linked
in its `Link.lean`, `etc/gen-link.py --common`), which the examples' Links take as `@` callees.

- **Stage 1, the one-member start and the client** (putget, linkv, linkvtxn, watchkv, cachekv):
  `newServer` (the member's configuration and `NewServer`), `StartServer` (`newServer`, `Start`:
  `wp_Start_built`), `Serve` (`v3rpc.Server`, `Listen`, `go gs.Serve(l)`; its spec takes the
  caller's ghost step from `grpcUp` to `grpcServeTok` and the caller's `Q`, since the step differs:
  `kv_served`, `grpcUp_noRefusal` then `kv_served`, or watchkv's `wk_served`), `NewClient`;
  `alloc1` (putget's and watchkv's allocations at a workload parameter). Each example's
  `premises` stay its own; `bootPremise_of` gives the shared form.
- **Stage 2, the three-member start** (putget3, linkv3, linkv3p): `NewMember` (`newServer`, the
  raft handler served at the peer address), `StartMember` (`NewMember`, `Start`); `alloc3`
  (putget3's `putget3_alloc`, linkv3's and linkv3p's `cluster3_alloc`). linkv3p keeps its own
  `startMember` over `NewMember` (its client listener before `Start`, the keepalive policy, the
  watch stream served).
- **Stage 3, the watch workload** (watchkv, cachekv, linkv3p's `MainWatch`): the types `KV`,
  `PutRec`, `Event`, `Writes`; `Gen(keys)`, `GenAll`, `Writer` (one client), `MaxRev`, `Collect`
  (generic over the watch's model and the caller's response lemma: watchkv's `resp_wk`, linkv3p's
  `resp_hist`), `Attempted`, `Check(name, put, ...)` (the panic messages each example's,
  verbatim), `checkOk_of`; `WatchBase.lean` and `Writes.lean` moved from watchkv (re-exported
  there). Kept: cachekv's `collect` (the cache's cancels, not `Err()`), linkv3p's `writer` (a
  client per put at random) and `checkOkH_of` (the history's `revAtH`).
- Statements: no `Results.lean`, `Adequacy.lean` or example `Main` spec changed; the programs the
  closed theorems name call `common`'s functions (their translations changed). Trust base 543
  axioms, every collection unchanged. `go test -race` passes for every example (linkv3p's
  `TestFailover` failed once under a concurrent Lean build, a timing flake; it passes on a quiet
  machine, before and after).

## Clean-up: unused declarations, the static `ownRaftPhys` an alias (2026-10-24, branch `cleanup/2026-10-24`)

The proof-cleanup skill's pass over `origin/lean` `5e1c1155a9`: 102 files, +442/-2,996 lines (net
-2,554), 258 declarations removed and 6 added. No closed theorem, exported result or definition
they reach changed; trust base unchanged (615 axioms, 4 `sorry`s, every collection); no function
left the verified count (`etc/verified-code.py`).

- **Unused declarations** (`etc/dead-decls.py`: 9,889 lines before, 8,115 after): 252 removed
  where no remaining code names them, in the main tree (-544 lines, 46 files) and in `RaftWitness/`
  (-1,477 lines, 44 files: mostly the part's copies of what the main tree removed on 2026-10-21,
  "Clean-up: unused declarations removed, ..." below). The build is the check of the uses that
  leave no trace in terms; those it found (`@[simp]` lemmas `dsimp` uses, the `op_simps`
  attribute's registration, a lemma used by dot notation, `omit ... in` prefixes) are why the pass
  keeps every `@[simp]` lemma and instance. Also kept on purpose: the auth store and Kubernetes'
  store (active plans), bbolt (unlinked), the modules no root imports (D22's `SnapSend*`,
  `RestorePre`, `SnapMint`; auth's `*Derive`), what a plan or design note names for work to come
  (D22's receiver lemmas `bkRestAt_boot`, `imageAt_*`, `keyView_of_keyImage`,
  `restoreLogOk_len`, `srvWTPool_take_two`, `consInv_withPh`, the freeze/swap of `InvApply`;
  mvcc's `muHeld_*`; `node_ready_receive_ns`, `snapDataOk_triv`, `SnapScopeIf.of_scope`; adt's
  `visitL_sublist`; the client's `kvErr_ne`), and the witness part's presented results
  (`Results.lean` imports `MemstorageInstance`, `ResultsDyn`, `Facts` "so the build checks them")
  and the witness-free accessors `notes/raft-witness.md` lists. Removed although a note names
  them: watch-cut's lifting lemmas `kv_cert_cmp`/`kv_cert_rev` (W2b; the plan finished without
  them) and the dedup plan's list of unused client and example lemmas ("Pending").
- **The static `ownRaftPhys` an alias of `ownRaftPhysC`** (-535 lines, -16 declarations): the
  bullet "The static `ownRaftPhys` is an alias" in the 2026-10-21 section below; the design in
  `notes/decisions.md`, "The static `ownRaftPhys` as an alias of `ownRaftPhysC`". Fingerprint
  (`.claude/skills/proof-perf/fingerprint.py --diff`): `ownRaftPhys` changed (its body), the
  private `ownRaftPhysDef` and `ownTracker` gone, `LearnerFlags`/`LearnersOk` no longer reached
  (they were through `ownTracker`'s body), and `CfgM.simple` now reached in the main tree too
  (through `ownRaftPhys`; its definition is unchanged) -- all reached by intermediate specs only.
- **Not done.** The remaining `Timeless`/`Persistent` instances nothing uses (about 30 in the
  witness part's ghost state): kept, a predicate's standard interface. The `muHeld_*` and D22
  lemmas above wait on their plans; if a plan changes course they are the next to go.

## Clean-up: unused declarations removed, proposals registered once, adequacy coverage (2026-10-21, branch `clean-up`, merged into `lean`)

The goal (the user, 2026-10-21): adequacy for all the raft/etcd code -- snapshots and
reconfiguration included, not only what today's closed theorems call -- with simpler proofs,
invariants and predicates, and no lemma that a complete etcd system's adequacy does not need.

- **`etc/dead-decls.py`** (new; needs an up-to-date `lake build`, `--assume-built` to read the
  `.olean`s as they are): this repository's declarations that no root (a `Link.lean` theorem, a
  `Results.lean` theorem) reaches through statements, definition bodies and proofs, per file,
  and the modules no root imports. Unlike the textual scan of "Dead code removed" it sees what
  the elaborated terms use; it does not see what leaves no trace in a term (`@[simp]`/`rfl`
  lemmas `dsimp` uses, a lemma named in a `simp` set it did not use, a definition behind a body
  Lean does not export, anonymous instances), so a removal is checked by the build and by a
  scan for names a remaining file still mentions. A matcher (`match_n`) shared by two
  definitions does not make its owner used.
- **Removed** (four commits, about 8,800 lines; trust base unchanged, `tcb-report.py --check`):
  in raft, the model-level safety results no linked result or closed theorem uses
  (`raft_dyn_committed_agree`/`_election_safety`/`_read_states`/`_read_index`, `log_matching`,
  `state_machine_safety`, `leader_completeness`, `is_Storage_MemoryStorage`/
  `memStorage_isStorage`) and their print lines in `Results.lean`; the old static model `Step`
  (`Protocol/Model.lean`, 400 lines), its derivation `step_of_stepC`, the `step_*`/`stepC_*`
  lemmas and the last simple-configuration spec forms (`FollowerStepResult`,
  `CandidateStepResult`, `HupOk`, the `*.simple` derivations); unused `raftOwn_access_*` loads
  and stores, tracker, memstorage, protobuf and log helpers. In the rest of the main tree the
  same, conservatively: kept whatever a remaining file names, `@[simp]`/`rfl` lemmas, `bbolt`
  (unlinked) and the auth store (the unlinked `AuthDerive`/`AuthReqDerive` derive its contract
  from the real store: future adequacy work). The curated etcd-level results nothing linked
  uses, as raft's: mvcc's watch guarantees (`watchGuarantee_unfiltered`, `watchRecvOk_*`),
  `csContract_noHook`, `kiCompact_kiCompact_le`, txn's history laws (`stateAt_revs`,
  `stateAtPfx_*`, `LogOk.snoc`, `NoDupKeysPerRev.*`, `sel_keys_nodup`), v3rpc's
  `intervalsOk*Stmt_*`, adt's `inorder_rotate*`/`maxEnd_eq_of_inorder`, with their print lines. `RaftWitness/` untouched (its own copies).
- **Proposals: one kind, registered once, proposed any number of times** (the user: "raft has
  a disjunction for proposals to be multi or single ... unnecessary"; then the design of
  2026-10-21: a public ghost step commits a data to its result predicate). The spec:
  `node_prop_register : propFresh γ d ={E}=∗ propIs γ d Q` (raft's public ghost step, once per
  data: the client commits `d` to `Q`), `node.Propose.spec`'s precondition `propIs γ d Q ∗
  propAu1 γ d Q` (`propArg`), its postcondition the error alone; committed entries as before
  (`isCommitted`, `entDataIs`), and `prop_collect : propIs γ d Q ∗ isCommitted γ L ∗ L[m] = e ∗
  entDataIs e (some d) ⊢ ▷▷□ Q (L.take m)`. The same `d` may be proposed again, each proposal
  with its own update. The ghost state (`Protocol/Ghost.lean`, `GhostState.lean`): the registry
  `d ↦ (γq, γd)` (`PropRec`: `Q`'s saved predicate, `d`'s map of deposits); `d`'s slot holds its
  results (`□` at every committed occurrence, each as `qRes γq`, a result carrying its own copy of
  the saved predicate, so that nothing in raft compares predicates: no later credit at a firing)
  and its deposits `k ↦ γt`, each unfired (the update `Propose` handed in) or fired (its ticket
  spent at an index within the log); a deposit's ticket `γt` (`propTk`) travels with the
  proposal and the leader that appends it records its index (`propIdx`: some deposit of `d` was
  appended there). Firing a committed entry of `d` (`LeaderCompleteness.lean`) fires the deposit
  its record names, which cannot have fired before (a fired deposit's index is within the log,
  the entry's past it). Gone: `propMulti`, the `once` flag, `propOnce`, `propOcc`,
  `propIdx_agree` (no longer true: two deposits of one `d`), the handle in `Propose`'s
  postcondition (`propRes`, `isProp`), raft's persistent `propAu` and the server's `srvPropAu`
  (each built only to be weakened to `propAu1`/`srvPropAu1`). The server keeps its interface
  (`srvPropArg`/`srvPropRes`): its bridge (`NodeBridge.lean`) registers then proposes, and its
  handle `srvIsProp` is `propIs` of the lifted predicate. The register (`examples/raft/kv`) retries a
  dropped proposal again (the Go code as on `lean`, `for Propose(...) != nil {}`): `KV.do`
  registers the operation's datum once and its loop's invariant is `True` (each attempt takes the
  registration and a new update from `kv_propAu`, whose premises are persistent); its invariant's
  escrow (`opSlot`, `firstOcc`) and `apply`'s dedupe handle a datum committed more than once, as
  before. (On 2026-10-21, before this design, the register stopped instead of retrying, and every
  proposal was "once" with the fresh token in `Propose`'s precondition: superseded the same day.)
- **Not done: `ownRaftGhost`'s `md : Bool`.** It restates `γ.reDyn.isSome`, and within
  `ownStepGhost` the mode is also `ghostRest`'s (`CfgStatic`'s `γ.reDyn = none`, the dynamic
  configuration). But at the static allocation paths -- `NewRawNode`'s `rnInit` (a bare
  `ownRaftGhost`), `RawNode.Bootstrap`, `RestartNode` -- `md = false` is the only carrier of
  `γ.reDyn = none`, so removing it adds that fact to their linked specs and to the server's
  start path: the fact moves, it does not go. Tried and reverted (2026-10-21).
- **Simple-configuration statements retired** where the caller can take the `C` spec
  (`becomeFollower`, `switchToConfig`, `ProgressTracker.VoterNodes`, `confchange.Restore`; net
  -190 lines). Kept: `raft.applyConfChange.specS`/`spec_simple`, a shared derivation for three
  static callers (`wp_rn_raft_applyConfChange`, `RawNode.ApplyConfChange`'s two static arms);
  since 2026-10-24 it returns `ApplyCCOkC (CfgM.simple cfg lrn')` with `lrn' = domSet s'.progress
  \ cfg`, read by `applyCCOkC_step` in `rawNode_applyCC_reseal` (below).
- **The static `ownRaftPhys` is an alias** (2026-10-24, branch `cleanup/2026-10-24-raftphys`; net
  -535 lines). `ownRaftPhys cfg r id s` is the sealed alias of `ownRaftPhysC (CfgM.simple cfg
  (domSet s.progress \ cfg)) r id s` (`ownRaftPhys_toC`/`ownRaftPhys_ofC`); `ownRaftPhysDef`,
  `ownRaftPhys_intro`, `ownRaftPhys_tracker` and the static `iNamed_phys`/`reseal` macros are
  gone, and every other static lemma keeps its statement, reproved from its `C` counterpart (most
  in one line). `ownTracker` (`InvTracker.lean`) with its lemmas and the conversions
  (`ownTracker_toC`, `ownTrackerC_toSimple`/`_toTracker`) went too: `ownRaftPhys_tracker_same`
  and `ownRaftPhys_intro_trk` (intermediate) now hand out/take `ownTrackerC` at the simple
  configuration, with `ownTrackerC_resimple` (a non-joint tracker is at its simple configuration)
  and `ownTrackerC_empty`. `applyConfChange.specS` returns `ApplyCCOkC`; `ApplyCCOk`/
  `applyCCOk_step`, `SwitchOk`, `LeaderSwitch`, `CommitOk` are gone. No exported statement
  changed (`ownRaftPhys`, `ownTracker`, `ApplyCCOk`, `SwitchOk`, `CommitOk` were in none). Still
  static: `ownRaftPhys` itself (its users: `rawNodeFresh`, `newRaft.spec`, `raft.loadState.spec`,
  `RestartNode`, `RawNode.Bootstrap`, `ownRawNode_static_open`) -- the static mode's view, which
  goes with the static mode.

**Adequacy coverage** (`Link.lean` theorems reached by a closed theorem -- `etcd_putget_safe`,
`etcd_putget3_safe`, `linkv_safe`, `linkv3_safe`, `etcd_partition_safe`, `etcd_txnlin_safe`, `etcd_watch_safe`,
`etcd_cache_safe`, `raft_kv_porcupine_safe` -- over the linked ones, 2026-10-21): raft 279/321, server
`etcdserver` 237/273, `v3rpc` 111/123, `apply` 87/90, `txn` 72/75, `read` 30/30, `mvcc`
138/177, `backend` 81/117, client 155/184, cache 91/149, btree 30/51, `adt` 25/28; the client's
`concurrency` (0/107), `recipes` (0/76) and `leasing` (0/140) are verified but in no closed
theorem. Raft's 42 unreached are the gaps the goal names: the snapshot path of the storage
(`MemoryStorage.ApplySnapshot`/`Compact`/`CreateSnapshot`/`SetHardState`/`InitialState`), every
public `RawNode` method (etcd drives raft through `node`), `node.ProposeConfChange`/
`TransferLeadership`/`ForgetLeader`, `confChangeToMsg`, the conf-change and `ConfState`
getters. The structural reason for reconfiguration: **etcd's server runs raft in the static
mode** (`RNMode.static`: `NodeStart`, `InvRaftNode`, `BuildGap`, `newRaftNode`), only the
register uses the dynamic mode; a dynamic-mode server needs the membership writers translated, a
stopping server and the rest of D21d (B) (decisions.md, the static-membership restrictions). With
it the static mode -- a second code path through every raft spec (`RNMode`, `CfgStatic`, the
static ghost state) -- could go.

## Witness support: the `RaftWitness` part (2026-10-21, branch `raft-witness`)

The witness work (W1-W4 below, done in place on the main raft and kv trees) moved into a parallel
tree so that it lands in `lean` without changing any main proof: `RaftWitness/{Code,TrustedCode,
GeneratedProof,ManualProof,Spec,Proof}/` (lean_lib `RaftWitness`, in the default build), and
`examples/raft/kvwitness` (its own Go module). The main `Code/`, `GeneratedProof/`, `Spec/`, `Proof/`,
`TrustedCode/`, `ManualProof/` and `examples/` (but `kvwitness/`) are `lean`'s exactly: raft at
`c8217eb9`, no witness. History: the move was pure renames (`git mv`), the main tree then checked
out from the merge base, `lean` merged, and the part set up on lean's Perennial (`a39a3d14c`).
- Translations: `etc/goose.py` projects `raft-witness` (fork `99cb9e2d9`, raft's packages and
  configuration, `RaftWitness/Code/**.toml`; raftpb's trusted no-op initializers copied into
  `RaftWitness/TrustedCode/`, its message table 10 long) and `kvwitness`.
- The part imports the main tree but never the main raft or kv (same declarations). The main
  modules it imported that reach them are copied into it: the Spec/Proof pairs of `slices.Sort`,
  `strings.Join`, `fmt.Sprintf`, `strconv.FormatUint` (its spec importing the part's raft `Base`
  instead of the server's `BaseApply`), `crypto/rand.Int`, `math/big.{NewInt,Int.Int64}` and
  protobuf-go's `proto.{CloneConfState,CloneEntry,CloneSnapshot,EqualConfState,
  MarshalConfChange(V2),UnmarshalConfChange(V2),SizeEntry}`; and the generated initializers of
  porcupine, lintest, protobuf's `internal/impl`, `internal/pragma`, `reflect/protoreflect`,
  `runtime/protoimpl` and `Proof/runtime/PkgInitExt` (it imports raft's translation), now
  generated by `etc/gen-init.py` for the part too (`PART_INITS`).
- Lean's raft changes since the merge base (the perf rewrites of `raft__Step/*`, `raft__send`,
  `stepLeader/*`, the trusted initializers in `Init.lean`) ported into the part's copies (a file
  the witness work did not change taken as is, the others merged three-way; one conflict,
  `MsgRest.lean`'s `local_leader`, resolved by hand); the part built at once.
- kv became kvwitness: Go package path `.../examples/kvwitness` (package name still `kv`), Lean
  namespaces `github_com.mit_pdos.etcd_grove.examples.raft.kvwitness`, the specs' qualifier
  `kvwitness.` (`etc/verified-code.py` finds them by it), the link list's `kvwitness_` names.
- Links `etc/gen-link.py --raft-witness`/`--kvwitness` (from `etc/link-lean-first-raft-witness.txt`,
  `-kvwitness.txt`: specs searched in both roots, the part's first); the `Link` of an `@` callee is
  looked up in its spec's root.
- Trust base: `etc/tcb-baseline.txt` unchanged (the copies' axioms have the main names);
  `etc/tcb-collections/raft-witness.txt`, 19 axioms (raft's and kv's, and `strconv.FormatUint`,
  which raft#168's `ReplicationSet.String` calls), no `sorry`; `raft_kvwitness_porcupine_safe` without
  `sorryAx`. `etc/verified-code.py`: raft-witness 291 of 360 functions, kvwitness 44 of 53.
- Not kept: W1's witness-free adjustments of the server, putget, putget3 and linkv (they use the
  main raft).

## Witness support, W4: the kv example with a witness (2026-10-21, branch `raft-witness`)

Closed theorem `raft_kvwitness_porcupine_safe` (`examples/raft/kv/Results.lean`) for the new Go entry
point `MainWitness()`: the cluster `StartClusterWitness([]uint64{1, 2}, 3)` (two voters and an
in-process `raft.Witness`, raft's static mode, no conf change) passes the randomized
linearizability test; same axioms as `raft_kv_porcupine_safe` (unchanged), no `sorry`; trust base
unchanged. On the way: `RestartNode` at a witness conf state, the Ready's witness requests
reported (to the cluster's witness, from the node, within the term budget), the witness at a term
bound (`InvWitnessIfaceT.lean`), kv's `witnessDeliver`. Details and the premises left:
`notes/raft-witness.md`, "W4".

# The snapshot path (D22) and the server

In status-history.md: the D22 stages "D22: T-S scoped" to "D22 S-d4 items 3-4 carried out", the server's construction (units N0-N4, items 4-8), the request path, the apply and txn packages, mvcc, the backend, and "Open work: the client→server path for Put/Get (and Delete/Txn), next steps" (its still-open items are in the summary above).

## Merge of raft-retarget into lean (D22) (2026-10-21)

Branch `raft-retarget` (D22, the snapshot track T-S: S-0..S-d4, S-f..S-i, S-g/S-h, the three fork
fixes; S-j/S-l and S-r designed) merged into `lean`. What the merge itself changed:

- The etcd pin is `goose-lean` `2aed163b1`: raft-retarget's three server commits (`8f793b820`,
  `d52eec43e`, `de825d8c6`) with lean's four watch-resume fixes (`watch-resume-fixes`
  `04375baaa..b3c29bc17`) cherry-picked on top (`cafce83d8`, `c15c7dda8`, `2e2dc077c`,
  `2aed163b1`; the trees differ from `b3c29bc17` by exactly the three server commits).
  `Code/.../etcdserver.toml` takes both sides' translated names (the partition hooks and the merged
  snapshot's sender); the etcd project re-translated, every project `--check` clean.
- raft's `Step` branches and `raft.send`: lean's proof-perf restructurings (joined flag and type
  splits) kept, with D22's premises put back in (the `tsSrc` certificate, `SnapStep`/`SnapLogStep`,
  the `stableTo` window).
- lean's examples `linkv`, `linkv3`, `linkv3p`, `linkvtxn`, `watchkv`, `cachekv` ported to the
  server's D22 contract the way D22 ported putget/putget3: `storage.dbOpensOk` replaces
  `mvcc.backendNoCompaction` in their `Main` specs and closed theorems (`Hdbo` for `Hnoc`), raft's
  no-transfer mode (`γ.reNoXfer = true`) beside the no-snapshot mode in their boot premises, the two
  new parts of `NewServer`'s result, the backend mutex's reader slots (`srvBemuReader`) in
  `etcdGrpcSlots_of_started` and putget3's `memberUp`.
- Trust base: lean 530 axioms (528 before D29's two), raft-retarget 538, merged 543 (lean's ∪
  raft-retarget's: since their common base lean's eleven new axioms and its six removed init
  axioms, raft-retarget's 13 new), 2 sorries. Collections:
  `backend.fileHolds` joins the six lean examples' (as it joined putget/putget3's in D22),
  `strconv.FormatUint.wp_proof` joins `snapshot.txt` (lean's `BaseApply.lean`).
- lean's clean-up (`etc/dead-decls.py`, merged into lean during this merge) against D22: the
  declarations it removed that D22's proofs use are restored (`csOpt_persistent`, `InvPbLog.lean`;
  `csOpt_csOptA`, `smPts_of_struct`, `ownSnapM_of_struct`, `InvPb.lean`: the merged snapshot's
  message); those D22 had touched but nothing uses stay removed (the old static `Step` model,
  `memStorage_isStorage`/`is_Storage_MemoryStorage`, `ownRaftGhost_alloc`, `nodeDriver_lb`,
  `runCfg_flw`, `XfOk.sub`, `initKsn_zero`, `isRaftMsg_sent`, `ownStepGhost_vcfg`,
  `isMessageC_of_ne`, `nstateRel_ready`, `isMessage_timeless`/`isMessageC_timeless`). D22's other
  new declarations nothing uses yet are kept (the track is in progress).
- No D22 name collision in the notes: lean's `decisions.md` has no other "D22" (the KV
  state-machine specs' D22 of `worktree-kv-sm-specs` is not on `lean`), so the track's headings are
  kept as they were.

## D22 receiver epochs, S1-S5: nothing persistent names what `store.Restore` writes (2026-10-22)

`notes/decisions.md`, "D22 receiver epochs, S1-S5 carried out" (S1-S4, branch
`worktree-agent-ac204083d5bd27672`) and "D22 receiver epochs, S5 carried out" (S5, branch
`worktree-agent-ab03038efa73b7686`). The store-level steps of `notes/snapshot-receiver-epochs.md`
§4, each commit a full build, no top-level statement changed, no re-translation, trust base
unchanged. S1-S4: the certificate without the index's count, the writer's state out of the batch
lock (`writerInv`), the four fields `Restore` writes shared by the locks (`fieldShare`),
`s.revMu`'s restoring mode, the readers' pool of the index's slots (the S1-S4 section:
`notes/status-history.md`). **S5a**: the readers' backend tokens in the pool's slots, a slot out
under the watchable store's lock (`wsDep`, `readerPool_checkout_ws`), the apply thread's and the
storage-version monitor's tokens retired readers (`storeReader_retire`; `mvcc.writerOwn` in
`apply.kvOwn`). **S5b**: `PhysNames`/`γ.withPhys`; `γ.cur` a fractional ghost variable of the
objects and physical names (`curAt`) shared by the fields' shares, `s.revMu`'s body, `writerInv`,
the pool and the writer's fragment; the physical facts (`physOk`) in the shares, `isStore` logical
(`isStore_withPhys`, `rfl`); a read transaction at the names its share pins (`isTxnRead` ∃ `p`);
`hookIs` = `hookOk` (persistent) ∗ `writerFrag` (the sole writer's, kept in `txn.kvWriter`).
Next (done since): S6, below.

## D22 receiver epochs, S6: `store.Restore` a true axiom, `watchableStore.Restore` proved (2026-10-22)

(Since restore R5f, 2026-10-24, `mvcc.store.Restore.wp_proof` is a theorem: `notes/restore-plan.md`.)

`notes/decisions.md`, "D22 receiver epochs, S6 carried out" (branch
`worktree-agent-a65035decfc6b261e`). **`mvcc.store.Restore.spec`** (`Spec/.../mvcc/store__Restore.lean`,
the axiom in `Proof/.../store__Restore.lean`; the docstring argues it line by line against
`kvstore.go:292-314` and names S-g2 as what would discharge it): over the caller's parts of the
store's current objects and names (closer, the watchable store's quarter and deposit, the writer's
fragment and retired token), never compacted, the sole writer at `L`, a new real backend holding
`[[], []] ++ R` extending `L`; back at fresh physical names the new closer, fragment and token, the
certificate and budget at the restored log, the old backend's `k + 1` tokens and the new one's
left over. A true spec needed one change to S5: `storeRegd` out of `physOk` into the writer's
invariant, where a restored backend's registration is pending until the next writer's lock
(`writerReg`, `writerInv_checkout`). **`watchableStore.Restore` proved** over the axiom (linked):
the synced watchers moved to the unsynced group with `restore` set, delivered up to their
`minRev`, no event delivered. The watch invariant: `restore` free in `WsOk`, `WsState.unsRst` in
`watchStoreInv`, the synced watchers' events up to their `minRev` in `popFacts`, an unsynced one's
`minRev` at most `max lo |Lc|`; `chooseAll`/`choose` clear the flag of members above `curRev`,
`syncWatchers` moves them to the synced group, `rangeEvents` allows `minRev > maxRev`. No caller
yet: `etcdserver.restorePre_of_apply` (`etcdserver/RestorePre.lean`) assembles the store half of the
precondition from `apply.kvOwn` and `srvKVCloser`, its docstring what S7/S8 must supply.

## D22 receiver epochs, S8a-S8c: no hook on the new backend before `SetBackend`; the future status; the callees (2026-10-24, branch `worktree-agent-a9a2649236a655331`)

`notes/decisions.md`, "D22 receiver epochs, S8 carried out"; plan `notes/snapshot-s8-plan.md` (two
commits, each a full build). S7f's open issue resolved: the new backend's batch-lock resource is
made at its open, before `ci.SetBackend` registers its names, and a hook in between would save the
old `ci`; Go relies on no commit then. **S8a** (backend): every commit is paid (`payIn`, now framed
into the hooks' triples, and `bgOk`'s `w ≤ ver`), the creator holds all payments (`bFresh`:
`wbInit` write-back tokens, `bOpen 1`), `hook_fresh_false` refutes a payment beside them, and the
open's batch-lock step receives them and gives `K` back (`newPostK`; `openPre`, `backend.New`,
`newBackend`, `OpenBackend` (axiom, generalized), `OpenSnapshotBackend`). **S8b** (apply protocol):
`ApplyPhys` with the backend's `wb`/`opn` names, `ApplyNames.fut` (announced backends, their
deposited `bFresh`), `batchLockInv`'s registration `applyRegd ∨ applyFut`; `ci_announce` (at the
open), `fut_resolve` (in a hook: registered since, or refuted), `ci_swap_au` restated (from the
announcement, the deposit back), `hooksOk_server_fut` (the server's hooks for the new backend).
No axiom added in S8a-S8b; no closed theorem's text; exported results with one more premise:
`cindex_hook_backend`, `cindex_hookFnSpec`, `backend_server_hooks`, `server_kv_backend_hooks`.
**S8c** (the orchestrator's decisions on W1-W4, `notes/decisions.md`, "D22 S8's four questions
decided" and "D22 receiver epochs, S8c carried out"): W3, the transport's peers right (`netPeers`,
`netTrIs`; `Transport.Start` and `AddPeer` restated, `RemoveAllPeers` new; `RNEnv.TS`, the raft node's
`stopped` carrying it to `onStop`'s `Stop`); W2 needs no `NewAuthStore` restatement in mode `.off`;
W1's decided `Rm` is not establishable at `Release` (a variant proposed); new axioms
`lessor.Recover`, `authStore.Recover`, `RaftCluster.SetBackend`, the gauge's initializer;
`NewMembershipBackend` proved; S8d's lemmas `kv_cert_jump` (W4) and `srv_be_swap`. Axioms 615 ->
620. Issue filed: `nonissues/etcd-rafthttp-leaderstats-followers-race.md`. Then W1 and W5
(`notes/decisions.md`, "D22 S8d's premises"): `snapTakenLb`, `storage.Release`'s axiom (620 -> 621),
the opaque `snap.dirReadOk`, `backend.renameOk`, `storage.releaseOk`, `storageSnap` and the bundle
`storage.snapOpensOk`; `os.Rename`, `DBFilePath` (now over the held file) and `OpenSnapshotBackend`
restated (an error implies the fact fails). **Left** (S8d): the open-work item above.

## D22 receiver epochs, S7f: the apply protocol per backend (2026-10-23, branch `worktree-agent-a5fae76133d772e18`)

`notes/decisions.md`, "D22 receiver epochs, S7f carried out" (two commits, each a full build).
**S7f-a** `ApplyNames` = logical names (`ci`, `st`, `fz`, new `cur`, `reg`) and the current backend's
physical ones (`ph : ApplyPhys`: `mt`, `wr`, `pend`, `m0`); `consInv` reads only the logical ones:
the current physical names a ghost variable (half the apply thread's, `curOwn` in `applyThread`
and `freezeY`), the registry of every backend's names, the retired backends' mirror halves
(`retiredInv`, bounded by `ciEff`, which never decreases); `batchLockInv` carries the registration
(`applyRegd`), so `commit_save_au` serves an old backend's `Close` (its retired case). Proved for S8:
`ci_swap_au` (the swap at `ci.SetBackend`'s store of 0) and `consInv_alloc` (the boot backend).
**S7f-b** `applyAll`'s post gives the backend after the batch (`∃ γ' TM' E' b'`, `beSucc`, `isServer`
at them; `AEnv.onBe`); `run`'s `applyRes` holds it per batch (`ApplyBe`). No closed theorem's text
changed, `bootOk`'s text unchanged (its protocol parts hold more, allocatable); exported
`applyAll_model` changed (the spec's post); trust base unchanged (539 axioms, 0 sorries).
**Left for S8** (`applySnapshot`): the new backend's batch lock needs its registration at
`OpenSnapshotBackend`, before `SetBackend` registers it: S8 needs the backend's guarantee that no
hook runs before the first write (Go's `run` commits only with `pending ≠ 0`), or a "future"
registry status; `ci_swap_au`'s premise `ciEff ≤` the snapshot's stored index; then the axioms S7
lists.

## D22 receiver epochs, S7: the server's fields and the objects' backends (2026-10-23, branch `worktree-agent-a9f17bc977f014063`)

`notes/decisions.md`, "D22 receiver epochs, S7 carried out" (five commits, each a full build).
**S7a** `s.uberApply` the apply thread's (`srvApplyKV` owns it; `applyConfChange`'s axiom takes it
owned). **S7b** half of `s.be` the apply thread's (`srvBeOwn`, in `srvApplyKV`), half `bemu`'s
(`bemuP s γbe`, with the backend's facts `srvBeRO`); the current backend a ghost variable
`AEnv.γbe` (half `bemuP`, a quarter the apply thread's, a quarter the write budget's); the write
budget `srvWTPool E γp` of the current backend, with the storage-version monitor's read token
(checked out per session; `srvSVRes s E` a `bemu` reader at `γbe` and the logger's);
`Backend()` returns some backend with its facts. **S7c** `AlarmStore.Recover` translated and
proved over `AlarmStore.restore` (names-only: +1 trust-boundary axiom, 539); the alarm store's and
the auth store's backend fields half their lock's, half their user's (`alarmBeOn`, `authBeOn`),
their apply contracts for whichever backend the user's half names (`alarmApplyOk`, `authApplyOk`,
given a write right lending it, `rwLens`); the server's environment with its objects' parts
(`srvRestOwnH`, `srvRestRWH`). **S7d** the lessor's `le.b` likewise (`lessorBackend` without
`↦□`, `lessorBeOn`, `lessorApplyOk`). **S7e** the cluster's `be` field owned by the apply thread
(`clusterBeOn`), its contract for whichever backend it names (`clusterApplyOk`, `roLens`);
`bootOk` restated (`#Hisc`, a new row `HclBe`): a change of the closed theorems' bootstrap
premise; `srvEnvOk` pins the objects' parts to the store's backend (`srvObjsOn`). Every closed
theorem's text unchanged; collections unchanged but `server` (the new axiom). **Left for S8**:
the apply protocol's per-backend names: carried out since (S7f, above); then `applySnapshot` itself
with the `Recover`/`SetBackend` axioms the decisions section lists.

## D22 the stored-index window (2026-10-23, branch `worktree-agent-abc119190b6e832f9`)

`notes/decisions.md`, "D22 the stored-index window carried out". Between `s.KV().Commit()` and
`s.be.Snapshot()` the apply thread holds the protocol frozen at its state `s`: its `Commit()`
asks the backend's hooks (`backend.commitReq`/`hooksReq`, through `store.Commit` and
`isKeyBackendG`'s `Req`, `mvcc.storeReq`) to trade `applyThread γA s` for `freezeY γA s` at the
consistent index's save (`commit_freeze_au`; `consInv` is now `consInvAt ∨ consFrozen`), every
commit while frozen stores `s.k` again, and the snapshot's observation reads `s.k` and the tracked
buckets in the committed data (`snapObs_window`, `srvBeSnapOk_window`); `unfreeze` gives the state
back. `createMergedSnapshotMessage.spec` and `snapBranch_send` take `RC' -∗ RS`. The window's
lemmas are in `etcdserver/SnapSendBranch.lean` (`commitReq_freeze`, `storeReq_freeze`,
`srvKVCommitOk_of_kv`, `srvBeSnapOk_window`). Restated: `bootOk`'s `inv applyN (consInv γA)` (the
window's token in the invariant). Trust base unchanged (538 axioms, 0 sorries); 11 collections
now list the backend's bbolt-boundary predicates (`isDB`, `ownDB`, `ownWTx`, `txDB`: `mvcc.kbReq`
names the real backend's commit request). Left for S-l
proper: the branch's assembly (`s.k = ai`, the rest model's `rb`), the key half of the image
(`keyView`), the compaction keys (`bkNoCmp`).

## D22 the backend over every bucket (2026-10-23, branch `worktree-agent-abc119190b6e832f9`)

`notes/decisions.md`, "D22 the backend over every bucket carried out" (D22c revisited,
`notes/snapshot-rest-buckets.md`). The backend's model tracks the buckets a client names
(`BParams.RB`; the real instance's `mvcc.restBuckets`): `rbData P S`, the writer's contents of
those, half a ghost variable in the batch lock and half the client's (`rbOwn`), which
`UnsafePut`/`UnsafeDelete`/`UnsafeCreateBucket`/`UnsafeDeleteBucket` update (`rbPut`) and the hook
keeps (`hookStep`); `backend.Snapshot`'s observation and post are over `rbData` too. The apply
package's environment gets `AEnv.RO`/`AEnv.RW` (the rest buckets and in-memory members; the write
right of the request kinds `dispatch` never reaches), the cluster's contracts update `RO` to the
model (`apply.restAfter`), the apply loop carries `srvRest E γr A` (`etcdserver/InvRest.lean`:
`restModel c0 bootLog L`), `NewServer` starts it at the boot state. `bkRestAt` and
`clusterBktOf` are now definitions over `restModel`; `imageAt_of_snap` takes `rbData P D =
(restModel …).bk` (`bkRestAt_of_rb`). Restated trusted statements: `bootOk` (fresh buckets
empty, `membership.clusterMem`, the `isCluster`/`isAuthStore`/`isAlarmStore`/`isApplyLessor`
contracts at `srvRestOwn`/`srvRestRW`), `lease.NewLessor`, `auth.NewAuthStore`,
`v3alarm.NewAlarmStore`, `EtcdServer.applyConfChange`, `semver.MustParse`, `backend.Snapshot`; no
axiom added or removed (538 axioms, 0 sorries). Left: the compaction keys (`bkNoCmp`), the
stored-index window (the image's index half, below), S-l proper.

## D22 S-l sender items: the `MsgSnap` owned, `store.Commit` proved; the stored-index window designed (2026-10-22)

`notes/decisions.md`, "D22 S-l sender items carried out" (branch
`worktree-agent-a13029e4d33860881`). Done: a `Ready`'s `MsgSnap` stays owned (`rnSnapMsg`: owned,
`isRaftMsg`, `termLB`) through `rnReadyData` (`rnMsgR`) and `processMessages` into `msgSnapC`'s bag
(`isRNMsgSnapC γ`), `rnSnapMsg_false` for the no-snapshot mode; `store.Commit` translated and proved
(no axiom), `srvKVCommitOk_of_kv` discharges S-h's `KV().Commit()` contract over `txn.isKV`;
`srvWTPool_take_extra`/`_two` (the merge's two write-back tokens); `rnRtBound_of_rtOk` (D22l's
bound from the batch's `rnRtOk`). Not done: the stored-index window (`consInv` frozen at `ai`
between `KV().Commit()` and `be.Snapshot()`): `backend.Snapshot`'s observation is a plain wand, so
the apply thread needs a quarter of the stored index's mirror *before* the call, which only a
commit's hook can hand it, and no contract on the commit path carries a resource out of the hook.
Designed (a hook request through `ForceCommit`, a frozen mode of `consInv`), not carried out; so
`srvBeSnapOk` for the server's backend and the image's index half stay `snapBranch_send`'s
premises, with the non-key buckets (`bkRestAt`, the all-bucket backend spec) and what the
no-snapshot mode hides (S-l proper). (Since 2026-10-23 the window and the non-key buckets are
carried out: "D22 the stored-index window" and "D22 the backend over every bucket" above.) The branch stays dead in `applyAll`. Trust base unchanged
(538 axioms, 0 sorries).

## D22 fork fixes: the snapshot file's release and the alarm store's race (2026-10-22)

The etcd pin moves to `goose-lean` `188113160` (two commits on `2aed163b1`, both approved by the user):
`8fd98af04` (`issues/etcd-alarm-store-snapshot-race.md`: `AlarmStore.Recover`, the upstream candidate's
fix; test `TestV3AlarmsDuringSnapshotInstall`, `-race`) and `188113160`
(`issues/etcd-release-snapdb-before-open.md`: `applySnapshot` calls `storage.Release` after opening the
snapshot's backend, the raft goroutine no longer does; deterministic test
`TestSnapshotDBKeptUntilOpened`). Re-translated (`etcdserver.lean`, `v3alarm.lean`); `raftNode.start`'s
and `applySnapshot`'s proofs unchanged (both changes are in the non-empty-snapshot branches they do not
reach); trust base unchanged (543 axioms, 2 sorries). For S-j: `s.alarmStore` stays read-only
(`srvAlarmStoreAddr s ↦□` holds through the snapshot path; `Recover` to be translated and proved), and
`snapDirInv`'s `Rm j` can be "the applied index is past `j`" (`notes/decisions.md`, "D22 fork fixes").

## D22 S-r carried out (proof): snapshots in the kv example, `raft_kv_porcupine_safe` re-closed (2026-10-22, branch `worktree-agent-a852fca4e45c1cc35`)

`notes/decisions.md`, "D22 S-r carried out (proof)". The Go change of the side branch below,
translated and proved: `run` installs a `Ready`'s snapshot (`decodeState`, `ApplySnapshot`) and
takes one every 100 applied entries (`encodeState`, `CreateSnapshot`, `Compact`), `deliverable`/
`deliver` pass `MsgSnap`. `raft_kv_porcupine_safe`'s statement unchanged, closed, its axioms unchanged
(342, Lean's three included). Raft carries a snapshot's data certificate (`snapDataOk`, the
cluster's `RaftNames.reSnapOkRaw`, every other cluster's trivial; not the design's `SnapData`
class) and hands a snapshot `Ready` only past the committed log handed out; raft's
`isInitialized` gains `ErrSnapOutOfDate`. The cluster is in raft's static mode (`KVStat`,
`ownRaftGhost_alloc_snap`, `RestartNode … sn := true`). The encoding is over any order of the
bindings (`StateEnc`), not a model round trip. No new axiom or `sorry`; trust base unchanged (543
axioms, 2 sorries). `RaftWitness/` unchanged (needed only if kvwitness takes snapshots). No Go bug.

- Next (not part of S-r): kv's liveness for a `do` whose operation commits inside a snapshot the
  replica installs (it waits forever: `run` does not answer the waiters of the operations the
  snapshot covers; the snapshot holds no per-operation results, so a fix would fail those waiters
  for a retry, or keep the results it needs). Done 2026-10-22, below.

## The kv example's snapshot liveness: done (2026-10-22, branch `worktree-agent-a6c9ce26ba53f6b32`)

`notes/decisions.md`, "The kv example's snapshot liveness: carried out". A replica's `do` whose
operation commits inside a snapshot the replica installs is now answered: the table of the
operations applied (`KV.applied`) maps each to its answer (the key's value right after it), the
snapshot carries it, and the install (`KV.install`) answers this replica's waiters among them with
the recorded value, what `apply` would have sent. `TestSnapshotCatchUp` reproduces the hang
deterministically (it fails without the fix) and checks the answer. Go: `putMap`/`getMap` write
and read both maps (`encodeState`/`decodeState` call them). Proof: `AppliedOk` over `AnsOk` (the
form `waitP` uses), `StateEnc` with the table's answers, `KV.install` proved (the waiter's
operation is the table's by `kv_deposited_minted`; no new invariant), `run`'s install branch calls
it; `raft_kv_porcupine_safe`'s statement and axioms (342) unchanged; no new axiom or `sorry`. No Go bug.

# The client, the watch client and the cache

In status-history.md: "watch-resume: the watch client's reconnection" (the stages of D25), the vertical slice, the watch slice, the client lease, units C1/C2a/P1-P4, the cache, recipes, leasing, concurrency.

## Perennial idioms: the watch client's three workarounds upstreamed (2026-10-22, branch `perennial-idioms`)

- **The Perennial pin was `537c426e0`** (since `f97c83add`, "dedup-pin"; Perennial `lean`: the three idioms, landed 2026-10-22,
  on `a39a3d14c`).
- **What moved to Perennial** (each general, no etcd names; `notes/perennial-changes.md`):
  - the synchronous SPSC channel: `Proof/go_etcd_io/etcd/client/v3/SyncSpsc.lean` deleted, its
    definitions and lemmas now Perennial's `Idioms/SyncSpsc.lean` (same names, in `Perennial`;
    `flagsOk` is `sspscFlagsOk`); `InvWatch.lean` and `WatchRecon.lean` import it;
  - the thread-token join: `InvWcJoin.lean`'s local join (`WcjNames`, `wcjInv`, `isWcj`,
    `wcjAdder`, `wcjDone`, `wcjDoneB`, `wcj_init`'s body, `wcjAdder_wand`, `wp_wcj_Add`/`Done`/
    `Wait`) deleted for `sync.tokJoin` at `wcjN` with the receipt `wcjL γS` (a running token of
    the stream's wait group); what stays is etcd's: the lending law `wcj_law` (the borrowed slots'
    tokens are in the stream's counter invariant), `wcj_init`, `wp_wgsWg_Add_wcj` (now through
    `lend_acc`), `wp_wcj_fork` (through `unlend_acc`) and the shared adder (`wgsWgShared`);
  - `wp_fork_tok_upd`: the local copy deleted, Perennial's used.
- **Proofs.** `waitCancelSubstreams` re-proved mechanically (the join's specs renamed);
  `newWatchClient`, `run`, `serveSubstream` and the rest unchanged. No statement of a closed
  theorem changed (every `Results.lean`'s `theorem ... :=` headers identical); the trust base
  unchanged.

## Clean-up: the watch client's joins, the one-attempt client, the init variants (2026-10-22, branch `cleanup`)

- **The watch client's proofs joined again** (proof-perf, as lean `7617c74d89`/`b9234c174f` did for
  the versions before D25). `watchGRPCStream.closeSubstream`: the removal from `substreams`/`resuming`
  was verified 17 times (the `outc`-nil case twice, the live case's three ways out of the `select`
  times five ways of closing); the `if ws.outc != nil { select }` is joined (`wp_join ... at next`)
  over its four ways, the close-or-fork `if` over its ways, so the removal is verified once and the
  macros `close_tail`/`close_rest` are gone. `watchGRPCStream.run`: the seven `if err := Send(..);
  err != nil { log }` statements joined in frame mode (the next iteration verified once), the
  substream-closing loop bound to its invariant only (`wp_join at (doFor ..) with [IH2]`), the
  unused-variables linter off for the theorem. CPU (user+sys, `lake env lean`, quiet machine):
  closeSubstream 52.2s -> 6.6s, run 148.0s -> 131.2s. Fingerprint unchanged.
- **The one-attempt client machinery deleted** (D31's follow-up; `notes/decisions.md` D31, "Done").
  Deleted: `clientKVOnce`, `kvOnce`, `isEtcdConn1`, `etcdInterceptorOk1`, `AttemptMode.one` (and
  `modePre`'s case), `clientKVOnce_api`; the one-attempt disjunct of `reqPre`, `kvReqPre`,
  `txnReqPre`, `putAuOk`, `txnAuOk`; `writeOnce`/`clientWriteOnce`/`txnWriteOnce` are now the
  refusal-free case alone (pure); the `MaxUnaryRetries' = 1` clauses of `New.spec`, `newClient.spec`,
  `Client.dial(WithBalancer).spec`, `Client.dialSetupOpts.spec`, the retry-bound clause of
  `Client.unaryClientInterceptor.spec`, `NewKV.spec`'s `kvOnce` clause; `etcdInterceptorOkM_split`
  over two modes. No axiom mentioned the one-attempt configuration (the interceptor, `dial` and
  `New` are proved), so the trust base is unchanged (543 axioms, 2 sorries, every collection). The
  examples' closed theorems' statements and their definitions are unchanged (fingerprint); the
  client results `client_put_end_to_end`, `client_delete_end_to_end`, `client_txn_end_to_end`,
  `putAuOk_of_box`, `txnAuOk_of_box` keep their text but `putAuOk`/`txnAuOk` lost the one-attempt
  disjunct (their update is persistent only; the at-most-once write is `Failover.lean`'s), and
  `AttemptMode` lost `.one` (reached through `isEtcdConn` by most client/cache/recipes results,
  which use `.any`/`.write` only: their meaning is unchanged). The retry-bound tracking
  (D21 M6), which no result used any more, went in a follow-up (branch `retry-bound`): `maxAfter`,
  `maxAfter_nones`, `retryOptsMax` (with its instance and `retryOptsMax_at`) deleted;
  `optApplyMax f k kp` is `optApplyKeep f kp` (the policy clause alone, `k` and its `max'`
  conjunct gone), and its lemmas follow (`optApplyKeep_ok`, `optApplyKeep_of_retryApplyOk(s)`, now
  over `[∗list]` instead of `[∗list] ;`). Specs whose statements changed (all intermediate:
  each is used by a proof, none is exported): `withMax.spec`, `withBackoff.spec` (return
  `optApplyKeep … true`); `reuseOrNewWithCallOptions.spec` (no `ks`, `mx`; `retryOptsAt` before and
  after instead of `retryOptsMax`); `Client.unaryClientInterceptor.spec` (no `ks`). The fingerprint
  differs only in those four spec definitions, the three deleted ones and `optApplyKeep` (no root
  line); the Results headers are identical; trust base unchanged (543 axioms, 0 sorries, every
  collection).
- **The init variants the init facts made redundant, removed** (the "Init facts" follow-up).
  `etc/gen-init.py`'s `CLOSEDCHAN` variant is gone (`gen_cc`, `lb_cc`, `CC_*`, the re-proof of
  `context`'s initialization `context_wp_initialize'_closedchan`, `PorcupineInitTable`): porcupine,
  lintest and the counter are generated in the ordinary form. kv joins `ROOTS`, so
  `examples/raft/kv/Init.lean` is generated (its hand-written re-proof of raft's initialization,
  `go_etcd_io.raft.v3.wp_initialize'_closedchan` with `CCInitTable`/`KVInitTable`, is gone), and kv
  and the counter join `PROGRAMS` (new generated `kv/PkgTable.lean`, `lintest/counter/PkgTable.lean`).
  Their adequacy proofs take the generated table and get `context.isClosedchanInit`, which their
  `Main.spec`s still take, from `context`'s `isPkgInit` (`context.isClosedchanInit_of_init`,
  `iPkgInit`); `RaftWitness/`'s `kvwitness/Init.lean` (hand-written: the part is not generated) is
  the ordinary form too, its adequacy at a plain table. Regenerated files that changed:
  `Proof/github_com/anishathalye/porcupine/Init.lean`, `examples/lib/lintest/Init.lean`,
  `examples/lib/lintest/counter/Init.lean`, `examples/raft/kv/Init.lean` (now generated), the new
  `examples/raft/kv/PkgTable.lean` and `examples/lib/lintest/counter/PkgTable.lean`, and the part's copies
  `RaftWitness/Proof/github_com/anishathalye/porcupine/Init.lean`,
  `RaftWitness/.../examples/lintest/Init.lean`. Closed theorems unchanged (fingerprint identical);
  trust base unchanged.

## The examples' clients: etcd's default configuration, one family of call lemmas (2026-10-22, branch `client-default`)

`notes/decisions.md` D31. linkv, linkv3, linkvtxn, watchkv and cachekv no longer set
`MaxUnaryRetries: 1`: their clients have etcd's default configuration, as linkv3p's (D29) and
putget's. A write is still sent at most once: each `Main` gets its member refusal-free
(`etcd_noRefusal` before `etcd_kv_started`) and passes `clientWriteOnce`'s refusal-free case.

- **The family.** Every example's calls of `New`'s client are `client/v3/ClientPutGet.lean`'s:
  `client_Put_own`/`client_Get_own` (persistent, putget), and over a client of members `ms`
  `client_Get_st`, `client_Put_rep`, `client_Put_st`, `client_Delete_st`, `client_Txn_st`.
  Deleted: linkv's `client_Put_once`, `client_Get_plain`, `client_Get_au`, `getReply_state`;
  watchkv's `client_Put_rev`; linkvtxn's copies (moved). linkvtxn keeps `client_List_st` and
  `txn_Commit_st` (its model's).
- **Statements.** No closed theorem changes; the programs they are about do. The `Apply`, `Check`
  and `writer` specs take `clientWriteOnce` instead of `clientKVOnce`.
- **Trust base.** No axiom added; `etcd_noRefusal` now in linkv's, linkv3's, linkvtxn's, watchkv's
  and cachekv's collections. `clientKVOnce` is no longer used by an example (kept, D31).

## Watches across a cut (2026-10-21, branch `watch-cut`, worktree `/shared/etcd-grove-wc`)

The plan: `notes/watch-cut-plan.md` (W0–W4). Today a watch is tied to one address and one member at
every layer (`NewStream`'s axiom, D25's resume proof, the per-member event facts, linkv3p's
`noWatch`).

**W0 done (Go only).** `TestWatchFailover` (`examples/etcd/partition/linkv3p_test.go`): Main's clients
(each of every bridge), a prefix watch from revision 1 through client 1, three put-only writers,
the bridges blackholed in turn for 14s each. The run (`-race`, 49s): 6285 puts, 6270 succeeded;
6277 events, revisions 2 to 6278, no gap or repeat, every successful put its event. The stream was
cut in all three blackholes: each time the events stopped for 12s (keepalive's 10s and 2s), and the
watch resumed on the member blackholed next (grpc's round robin), so the resume across members ran
three times. No finding for `issues/`. The workload stays in the test until W4 decides how Main
runs it (the plan's Q4); linkv3p's translation and proofs are untouched.

The lifting lemma, scoped (the plan's section): small, but the boundary is per member (D32 (b)),
and a resume at a lagging member needs a cluster-wide `startRead` case (W2). The examples'
`go.mod` files now replace etcd by the translation's pin `b3c29bc17` (they were at `8a24be2a3`,
before the watch-resume fixes F1–F4). D32 approved. W2a done: mvcc's progress bound comes from etcd's own guard
(`progressIfSync`'s `rev < w.startRev`), so a watch's create needs nothing of the member it reaches
(`startRead` removed; the watcher's bit `now` is the server's). W2b done: the lifting lemma
(`kv_cert_cmp`, `KVCertCmp.lean`). W2c done: linkv3p's members serve the watch stream and export its
registration (`memberServed`); `etcd_partition_safe`'s step bound is now `n + 2 ≤ 2^29` (watchkv's), and
its collection gains 8 axioms already in watchkv's. W1 done: D32 carried out (`NewStream` over a list of addresses,
the stream at one of them with its spec; the bridge forwards streams; no axiom added). W3 done (W3a: the history model; W3b-1: the
contract's model a field, `watchLaws`; W3b-2: `run`'s epochs at members, the stream at any member
of the connection, D32).

**W4 done (2026-10-22): `etcd_partition_watch_safe`.** `MainWatch(nw, nops, sched)` (Go, with
`startCluster` shared with `Main`; `TestMainWatch` under `-race`): watchkv's workload over the
cluster under the partitioner, writers through clients picked at random, a prefix watch through
the first client, the check that it reported exactly the writes. Its closed theorem: no panic, no
stuck thread, the result `WatchOk`, `WatchFailed` or `WatchEnded`, for every schedule, under
`etcd_partition_safe`'s hypotheses (but `Run`'s bounds) and watchkv's. The proof's pieces: the clients'
watched logs are prefixes of history logs (`histWL`: a member's logs of at most two revisions are
prefixes of the start log its store sealed); `watchLaws_hist`; a client of several members
(`watchConnFacts_of_members`, `isNewClient_watcher_of`); watchkv's per-server facts over the
history (`linkv3p/WatchHist.lean`); `startCluster`'s spec, with `Main` over it (its theorem
unchanged). No axiom added (530 axioms, 2 sorries); linkv3p's collection gains 7 entries, the watch
client's stream axioms, all in watchkv's (487 entries).

## Read retries (2026-10-21, branch `read-retry`)

`notes/read-retry-plan.md`, `notes/decisions.md` D29. linkv3p's clients have the client's default
configuration (`MaxUnaryRetries` unset: 100 attempts). A read that fails with `Unavailable` is
retried on the next member, so in the tests no read fails. A write is still sent at most once.

- **Why a write is not resent.** The retry interceptor resends a `nonRepeatable` call only after a
  **refusal**: an auth error, a learner's refusal, or grpc's old balancer's "no address" or "no
  connection". linkv3p's members never send one (D29's new axiom `etcd_noRefusal`, by etcd's code:
  authentication off, voters). The bridges pass the fact on.
- **The client proves it.** The interceptor's contract has a third mode, a write on a
  refusal-free connection with scalar call options. Its loop's retry paths are contradictions
  there: the context error returns for `nonRepeatable`, a token refresh follows an auth refusal,
  and `isSafeRetry` is `true` only on a refusal or for a read.
- **The descriptions.** The errors' descriptions (`errDesc`) are a function of the error through
  `status.FromError`, `errors.Is`, rpctypes' initializers, and `rpctypes.errDesc_etcdError` (the
  second new axiom).
- **The tests.** `TestWriteOnce` checks that no put is applied twice under cuts. `etcd_partition_safe`'s
  statement is unchanged.
- **Trust base:** +2 axioms (530 axioms, 2 sorries) and restated specs (D29).

## Keepalive and failover on a silent partition (2026-10-21, branch `keepalive`, merged into `lean`)

`notes/keepalive-plan.md`, `notes/decisions.md` D28. `clientv3.New`'s configuration may enable
gRPC keepalive (`clientCfgOk` no longer requires `DialKeepAliveTime ≤ 0`; `dialSetupOpts`'
branch proved, its dial option `.keepalive`, which sets no interceptor and no resolver). linkv3p's
clients ping every 10s (grpc's floor) with a 2s timeout, and its members' gRPC servers take etcd's
`embed` policy (pings every 5s allowed): without it grpc's server refuses the pings (`GOAWAY
too_many_pings` after 31s, a probe). `TestFailover` now cuts member 1 by a blackhole alone: the
calls hung on it fail at a keepalive close, each client finding the dead member on its own (a
client pings only with calls in flight, as etcd's server requires), and then every client works
through the other two. `etcd_partition_safe`'s statement is unchanged. Trust base: +2 axioms
(`grpc.WithKeepaliveParams`, `grpc.KeepaliveEnforcementPolicy`: 528 axioms, 2 sorries).

## Client-member cuts in linkv3p (2026-10-21, branches `client-cut` and `failover`, merged into `lean`)

`notes/client-cut-plan.md`: the schedule of `linkv3p`'s `Main` also cuts and mends the link
between each client and its member, through a copy of etcd's integration tests' bridge
(`third_party/bridge`), and the clients recover (gRPC re-dials; clientv3's calls wait for a
connection, `WaitForReady`). **`etcd_partition_safe` is re-closed over it** (K0, K1, K3 done): linkv3p's
`peerStep`, `clientStep`, `startBridge`, `partitioner`, `Main` and `Adequacy` over the bridge.
**The bridge is part of the network** (`notes/decisions.md` D26, the user's decision): its code
is not verified; the calls linkv3p makes (`New`, `Blackhole`, `Unblackhole`, `DropConnections`)
have trust-boundary specs over one axiomatized predicate (`bridgeAt`), `New`'s giving the
forwarding fact (the bridge's address serves what the member's does): 5 axioms, exactly what
`etc/tcb-collections/linkv3p.txt` gains (463 -> 468; the global baseline 521 -> 526 axioms, 2
sorries). The network model already let every attempt fail, so the theorem covered client-member
failures before the bridge; the bridge makes the test produce them. (A first K1, a relay's 16
axioms over `net`'s connections with the bridge's 11 functions proved, K2, was carried out and
then removed: D26, the branch's history.) Findings: a second `Blackhole` of a bridge panics
(`nonissues/etcd-bridge-blackhole-twice-panic.md`; `clientStep` skips it, `Blackhole`'s spec takes
the bridge not blackholed); the test's occasional minutes-long runs were porcupine's check, not
the network (a failed write stays pending in linkvtxn's model: `TestMainRun` and `TestClientCuts`
run 3 clients; the plan's K0). `go test -race` passes. **K4, failover (2026-10-21, branch
`failover`, `notes/decisions.md` D27):** the gRPC boundary and the client over a list of endpoints
(each attempt to one of them; streams, so watches and the lease keep-alive, at one), a call through
a client of several members at the conjunction of their specs
(`Proof/go_etcd_io/etcd/client/v3/Failover.lean`; since 2026-10-22 the `_any` results of `client/v3/Results.lean`), linkvtxn's `Apply` for such a client, and
linkv3p's three clients each of all three bridges; no axiom added, the closed theorem's statement
unchanged, the other examples' statements at one endpoint. `TestFailover` shows every client
working while one member's link is cut.

# The examples and their closed theorems

In status-history.md: the partition stages ("Partitions, S0" to "S3b"), linkv-txn stages A-F, "D20: linkv3", "D21 M5: putget3", "Item 9, stage 3: the closed theorem" (putget) and their earlier stages, the register example.

## linkv3p over linkvtxn's workload (2026-10-20, branch `linkv3p-txn`, worktree `/shared/etcd-grove-lt`)

`notes/linkv3p-txn-plan.md`, done: **`etcd_partition_safe`** (the partitioned three-member cluster,
clients at every member, for every cut/mend schedule) is re-closed over **linkvtxn's KV
workload** -- gets, lists, puts, deletes, transactions and compare-and-sets, checked by porcupine
against the model of etcd's KV -- in place of linkv's Puts and Gets, on exactly its previous
trust base (`etc/tcb-collections/linkv3p.txt`: 463 axioms, no `sorry`; the global baseline
unchanged, 521 axioms, 2 sorries). The Go program's `Apply`/`Check` call `examples/etcd/txnlin`
(`TestMainRun` with partition schedules and `-race` pass). The proof: the members keep etcd's
`DeleteRange`/`Txn` registrations (`memberServed`), `clientOk` is linkvtxn's `Apply` premises,
`Main` allocates linkvtxn's invariant, and `Apply`/`Check` restate linkvtxn's triples over the
client slice; no server, client or raft proof changed (`notes/decisions.md`, "linkv3p over
linkvtxn's workload"). `verified-code.py`: linkv3p's 6 functions (109 lines) verified.

## cachekv: `etcd_cache_safe`, watchkv through etcd's cache (2026-10-20, branch `cachekv`)

Goal: `etcd_cache_safe`, a closed theorem like `etcd_watch_safe` for a program whose watcher reads through
etcd's cache. Done: closed, with watchkv's four checks unweakened.

- **The program** (`examples/etcd/cache`; client `127.0.0.1:23873`, peer `127.0.0.1:23883`, until 2026-10-22 `23851`/`23861`; its own
  module, watchkv's replaces and the cache module's): watchkv's `Main` (the Puts `genAll` picks,
  keys `ck/k0..2`, one member, a one-attempt client, `nw` writers, `collect`, `check`) with the watch
  `cache.New(cli, "ck/")` (default options), then `c.Watch(wctx, "ck/", WithPrefix(),
  WithRev(2))` before any write. `collect` ends on `Canceled || CompactRevision != 0` instead of
  `Err() != nil`: the cache's error responses are cancels, and its channel contract says nothing
  of the unexported `closeErr` that `Err()` reads. `go test -race` passes (`TestMainRun`,
  `TestCheck`, `TestMaxRev`, `TestCollect`).
- **The cache's API and spec allow it**: a cache watch from revision `2` (`Cache.Watch.spec`,
  `cache_Watch_delivery`) is, unless it ends with a cancel, exactly etcd's events under the range
  from revision `2` on, each batch certified by etcd's step (`certChain (etcdStepCert pfx) p₀ bs`,
  `p₀ < 2`); a watch the cache cannot serve from its history (its first `Get` after a write, or
  more than `HistoryWindowSize` revisions behind) ends with a compaction's cancel, `WatchEnded`.
  So the four checks hold unweakened (`CacheFacts.lean`: `step_ck`, `certChain_ck`, `log_ck`, from
  watchkv's `wk_log`, `revEvs_low/hi`, `evFact`).
- **Proofs** (`Proof/.../examples/cachekv/`): reused from watchkv: the workload (`watchkv.workload`,
  `WkLog`, `wk_log`, `srvNoDupKeys_wk`), `revAt`, `evFact`, `watchkv_alloc`, `wk_served`,
  `cert0_of_server`, `client_Put_rev`. New: `Defs` (names, ports, `CheckOk`), `Writes` (the client's
  KV state in `client.kvClientInv`, `put_au` from it), `CacheFacts`, the functions' specs and proofs
  (copies of watchkv's but `collect`'s, which follows the cache watch's received log, and `Main`'s,
  which builds the cache's client and calls `cache.New` and `Cache.Watch`), `Adequacy`
  (`etcd_cache_adequate`), `Results` (`etcd_cache_safe`, `#print axioms`); linked (`etc/gen-link.py
  --cachekv`, `etc/link-lean-first-cachekv.txt`), initialized (`etc/gen-init.py`: `ROOTS`,
  `PROGRAMS`, and a `SPECIAL` entry for the cache package, whose `Init.lean` is new: its four
  translated error variables, `cacheInit`).
- **Spec changes** (statements of existing theorems unchanged):
  - `client.kvRangeAu` (`kvAnyAu` at the ranges; `kvAnyAu_range`, `kvRangeAu_of_inv`, no workload
    premise): the cache's gets need only ranges' updates, and watchkv's workload lets a client
    deposit only the plan's puts, so `kvAnyAu` is unavailable. `kv_get_server`,
    `isEtcdKVE_of_kv`, `isEtcdClient_of_server`, `isEtcdClient_of_new` are corollaries of new
    `_r` versions.
  - `isEtcdKVE` (the cache's client contract) asks only for gets without a sort option
    (`sortSet = false`; the cache's two gets do not sort): a sorted get's client needs
    `sortNamesOk`, whose `rpctypes.ErrInvalidSortOption` part no package fact gives. The `_r`
    lemmas drop `sortNamesOk`; `kv_get_server_r` takes `sortNamesIf` of the get's flag.
- **`etcd_cache_safe`'s hypotheses**: exactly `etcd_watch_safe`'s (at cachekv's configuration,
  `cachekv.premises`, with `noRetryableStreamErr` until watch-resume's S1e); the cache's thread bound follows from
  `n + 2 ≤ 2 ^ 29`.
- **Trust base**: `etc/tcb-collections/cachekv.txt`, 477 axioms: watchkv's 474 and three of the
  cache's trust boundary (`context.Err.wp_proof`, `fmt.Printf.wp_proof`,
  `time.Duration.String.wp_proof`), all in the baseline (519/2 unchanged; every other collection
  unchanged); no `sorry`.
- **Not done**: a check of the cache's `Get` after the writers (each key's value the last write's
  at the cache's revision). Not cheap: `Cache.Get`'s answer is etcd's state at the cache's
  revision (`isEtcdKvs`), which may be above the last watched revision (a Put that returned an
  error may still apply), so the program would read the watch up to the `Get`'s revision, and the
  proof needs a lemma relating `stateAt` of a watchkv log to the puts' `revAt`s (none exists).

## linkv-txn stage G: `etcd_txnlin_safe` (2026-10-20, branch `linkv-txn-g`)

**The closed theorem `etcd_txnlin_safe`** (`linkvtxn/Results.lean`, `Adequacy.lean`'s
`etcd_txnlin_adequate`): every real execution of `examples/etcd/txnlin`'s initialization followed by
`Main(clients, ops)` -- one member in process, a one-attempt client, `clients` clients of `ops`
random operations of robustness's `EtcdPutDeleteLease` workload without leases and stale reads
(gets, lists, puts, deletes, multi-operation transactions, compare-and-sets), porcupine's check
against the model of etcd's KV, a panic on `Illegal` -- has no stuck thread and no panic, and
`Main` returns `Ok` or `Unknown`. Its hypotheses are `linkv_safe`'s at linkvtxn's configuration;
**its axioms are exactly `linkv_safe`'s** (3116; the collection `etc/tcb-collections/linkvtxn.txt`
equals `linkv.txt`, retired with linkv on 2026-10-22, D34), no `sorry`. `etc/verified-code.py`: all 46 functions of `linkvtxn.go`
verified.
- **Go change** (re-translated; the tests pass): `genFrom` builds its two transaction shapes as
  struct literals (`mkTxn`, moved to the tests, branched five ways on its slices' lengths); a
  multi-operation transaction's operations take the same picks as before.
- **The generator** (`GenLemmas.lean`, `workloadKeys`, `pick`, `genFrom`, `Gen`): every input is
  one `Apply` takes (`GenIn`: decodable, the workload's keys, a transaction not empty);
  `workloadKeys`, `pick` and `genFrom` need no package fact (`lintest.genSpec` gives none).
- **`Check`, `Main`** (as linkv's): `Main` registers the four KV methods (`etcd_kv_started`) and
  allocates the invariant at the boot state (`Boot.lean`'s `linkvInv_alloc_boot`: the empty store
  at revision `1`, good, the model's initial state); `MainDefs.lean`, linkv's premises at
  `linkvtxn`'s ports and names; `etc/gen-init.py` emits `linkvtxn`'s `Init.lean` and
  `PkgTable.lean`; `etc/gen-link.py --linkvtxn` opens the driver's package and assumes
  `NaInvG` (porcupine's checker), as `--linkv`.

linkv stays: `linkv3` and `linkv3p` run its `Check`; whether linkvtxn's workload replaces
linkv's there is a later plan. (It did in linkv3p, "linkv3p over linkvtxn's workload" above;
linkv and linkv3 were retired on 2026-10-22, `notes/decisions.md` D34.)

## watchkv: `etcd_watch_safe`, the watch example's closed theorem (2026-10-20, branch `watchkv`)

Goal: `etcd_watch_safe`, a closed theorem (as `etcd_putget_safe`/`linkv_safe`) for a Go program that
watches one member's writes. Done: closed, with the four checks (decisions.md, D23).

- **The program** (`examples/etcd/watch`; client `127.0.0.1:23872`, peer `127.0.0.1:23882`, until 2026-10-22 `23831`/`23841`):
  `Main(nw, nops)` picks the writers' `nw * nops` Puts first (`genAll`, keys `wk/k0..2`, values
  `a..d`), starts one member as putget's, a client with `MaxUnaryRetries: 1`, a prefix watch
  `cli.Watcher.Watch(wctx, "wk/", WithPrefix(), WithRev(1), WithProgressNotify(),
  WithCreatedNotify())` in a `WithCancel(Background())` context, `nw` writers (a `WaitGroup`;
  each Put that returned no error logged with its revision under a mutex), takes the log, reads
  the watch up to the highest successful revision (`collect`; `WatchEnded` if the channel closes or
  a response errs first), cancels, and checks (`check`: every event a put, revisions exactly
  `2, 3, ...`, each event a Put tried, every successful Put the event at its revision); a
  violation panics. `go test -race` passes.
- **The fixes (D23).** Finding 1: `NewServer.spec` exports 64 watchable-store readers
  (`srvWatchReaders`); `progressReportIntervalMu`'s reader slots are pooled in v3rpc's package
  fact (`v3rpc.intervalPool`, borrowed against a thread token in `GetProgressReportInterval`;
  `etc/gen-init.py`'s v3rpc entry: v3rpc's `Init.lean` is the one regenerated existing file).
  Finding 2: the workload record `SrvWorkload.writes` (every client deposit's op satisfies it;
  `putgetWorkload`'s is `True`), certified watch steps, `srvNoDupKeys` over certified sealed logs,
  derived for watchkv (`srvNoDupKeys_wk`). Finding 3: the Puts are picked before the member starts,
  so the workload is `workload (tried.map pairOf)` and every revision `≥ 2` of a certified log is
  one put of a pair tried (`wk_log`, `WkLog`); `collect` proves the events are puts at `2, 3, ...`
  of pairs tried, each the store's put at its revision (`revAt`), and `check`'s premise
  `CheckOk` follows with the Puts' replies (`okFact`, `revAt_agree`).
- **Proofs** (`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/watch/`): `Workload`, `LogFacts`,
  `WatchModel`, `WatchFacts` (`resp_wk`), `Writes`, `Alloc` (`watchkv_alloc`), `Served`
  (`wk_served`: the cache's `etcd_cache_served` keeping `Put`; `cert0_of_server`), the functions'
  proofs, `Main`; linked (`etc/gen-link.py --watchkv`, `etc/link-lean-first-watchkv.txt`),
  initialized (`etc/gen-init.py`: `ROOTS`, `PROGRAMS`; new `Init.lean`, `PkgTable.lean`), closed
  (`Adequacy.lean`'s `etcd_watch_adequate`, `Results.lean`'s `etcd_watch_safe`, `#print axioms`).
- **`etcd_watch_safe`'s hypotheses**: putget's at watchkv's configuration (`watchkv.premises`, with
  `noRetryableStreamErr` until watch-resume's S1e), the marked `EofFromIoInit`, `ClosedchanFromContextInit` and
  `EofOkFromIoInit` (false under the then Perennial pin; gone since "Init facts" above), the client watcher's classes
  (`ErrorStringNoGRPCStatus`, `ContextErrsClient`; `errors`'/`fmt`'s/`rpctypes`' assumptions),
  `n + 2 ≤ 2 ^ 29` (the interval pool's reader limit), `0 ≤ nw < 2 ^ 31`, `0 ≤ nops`,
  `nw * nops < 2 ^ 62`. Result: the main thread returns `0`, `1` or `2`, no thread stuck or panicked.
- **Trust base**: `etc/tcb-collections/watchkv.txt`, 480 axioms: putget's 465 and 15 of the watch
  path (grpc's stream axioms, `grpc.serveStream`, `context.WithCancelValCtx`, `rand.Int63n`,
  `mvcc.ReportEventReceived`, `streamKeyFromCtx`, `v3rpc.isClientCtxErr`, ...), all already in the
  baseline (525/2 unchanged; every other collection unchanged); no `sorry`.
- Every existing closed theorem's statement is unchanged; every existing generated file is
  byte-identical but v3rpc's `Init.lean` (stage 1).

## The key-value store example and its porcupine test (2026-10-19, branch `kv-porcupine`, merged into `lean`)

The register example (`examples/register`) is now `examples/raft/kv`: a replicated string-to-string
key-value store on a cluster of three raft nodes (`Put`, `Get`, `Append`, and `Read` by read
index; reconfiguration `RemoveMember` and `TransferLeadership` kept), with a randomized
linearizability test on porcupine and a closed theorem that the test never fails. No crash or
restart (as before).

- **The Go program** (`examples/raft/kv/{kv.go,cluster.go,check.go}`, runnable): `StartCluster` starts
  the cluster (the register's `Main`'s bring-up); `check.go` has the store's porcupine model
  (`Model`: the state an immutable `map[string]string`, `Step` copies before it writes, `Equal`
  and `Hash` over the map), random traffic (`Gen`: Put/Get/Append of keys `a`-`c` and values
  `000`-`999` on random replicas, from `primitive.RandomUint64`), `Check` (lintest's `Run` with
  the store as the library) and `Main` (4 clients of 25 operations, counter clock, panic unless
  `Ok`). `go test` (also with `-race`) passes: unit tests of the store and the encoding, model
  tests (a stale read, a phantom value and an impossible order rejected), and `Check` with 8
  clients of 50 operations under both clocks; `go run ./cmd/kvcheck` runs `Main`, and with flags
  larger tests (8 clients x 200 operations take about a second; 16 concurrent clients make
  porcupine's unpartitioned search exponential, which the verified checker's lack of
  `Partition` does not let us avoid).
- **The specs** (`Spec/github_com/mit_pdos/etcd_grove/examples/raft/kv/`): `Put`/`Get`/`Append`
  logically atomic over the store's state `rkvVal γr m` (`KVMap`: every key's value); `Read` with
  lower bounds as before. The state's ghost variable holds the history (a map is not countable),
  `rkvVal γr m` is the client's half at a history whose fold is `m`. The operation credits
  (`opCred`) are gone: `do`/`Read` loop forever in Go at `maxSeq` (the driver could not supply
  credits through `applySpec`). Keys and values are bounded by `2^61` (with `2^62` each,
  `encode`'s capacity overflowed an `int`; found by the port).
- **The test's proof**: `ModelDefs.lean` (`kvS`, the model over boxed `Input`s and strings; a
  boxed `Input` determines its fields, `boxIn_inj`, from the deterministic field getters); the
  model's closures, `Gen`, `Check`, `StartCluster`, `Main`; `Init.lean` (the package's
  initialization carrying `context.isClosedchanInit`, as the counter's), `Adequacy.lean`
  (`kv_adequate_of`, the bundle with iris-lean's `NaInvF`), `AdequacyLinked.lean` (`raft_kv_adequate`)
  and `Results.lean` (`raft_kv_porcupine_safe`): every real execution of `initialize'(); Main()` of
  fewer than `2^63` steps has no stuck thread and no panic, so porcupine answers `Ok`.
  `Check`'s `apply` cannot hand the driver's atomic update to the store's specs directly (the
  driver's is a one-shot update, the store's take Iris's abortable `AU`, and the masks differ):
  `Check` keeps a copy of the store's state in an invariant (`checkN`) and builds the store's
  `AU` from the driver's, committing both at the store's linearization point (`kvAu_of_run`).
- **Trust base**: `etc/tcb-collections/kv.txt` (the register's, renamed) matches unchanged: 24
  axioms (the raft/protobuf trust boundary, `fmt.Errorf`, `context.ErrAny`, the untranslated
  initializers' `opaqueInitsOk`/`initFuncsOk`, `initLb_of_spec`) and, since the merge with `lean`
  (Perennial `e81f4a6ce`, its initializers proved), no `sorry`; lintest and porcupine add none.
  `etc/tcb-report.py --check` after the merge: 525 axioms, 2 `sorry`s, `lean`'s.
- **Workarounds** (Perennial gaps, recorded in `notes/decisions.md`, "The key-value store's porcupine
  test"): `context`'s `isPkgInit` lacks `isClosedchanInit`, so `kv/Init.lean` re-proves raft's
  initialization over porcupine's `context` re-proof (`wp_initialize'_closedchan`, ~130 lines);
  Perennial's `allG` has no `NaInvF`, so the bundle adds it.
- **Renames**: `register`→`kv` (modules, `etc/goose.py` project `kv`, `etc/gen-link.py --kv`,
  `etc/link-lean-first-kv.txt`), and the example's own names that clashed with the server's in
  `Perennial.EtcdGrove` (`KVNames`, `kvInv`, `kvN`, `kvVal`) carry the prefix `rkv`.

## Porcupine: adequacy of the counter example (2026-10-19, branch `porcupine-nainv2`)

A closed theorem about executions of porcupine's real (translated) code, with no Iris in its
statement: `counter_adequate`
(`Proof/github_com/mit_pdos/etcd_grove/examples/lib/lintest/counter/Adequacy.lean`).

- **The program.** `Main()` (`examples/lib/lintest/counter/counter.go`, new; `go test` calls it)
  runs `Check(lintest.CounterClock(), 4, 10, 0)` -- 4 goroutines of 10 operations each of a
  counter under a mutex, traced with a counter clock, the trace checked by porcupine's
  `CheckOperationsVerbose` with no timeout -- and panics unless the answer is `Ok`.
  `counterProgram` is `initialize'(); Main()` of the counter package.
- **The theorem.** From any state with no package initialized (`IsInit σ`) and one live
  thread, every real execution of `n < 2^63` steps (`RealNsteps n`): if the main thread has
  finished, its value is `#()`; every thread is a value or can step; no thread has ended in a
  panic. So for every interleaving of the clients and every choice of the scheduler, porcupine
  answered `Ok` on the recorded trace: a non-`Ok` answer would have made `Main` panic.
- **Premises.** As the register's ("Adequacy of the register's driver"): the Go semantics
  (`GoGlobalContext`, `GoLocalContext`, `go.Semantics`, `counter.Assumptions`, which includes
  every import's), `context`'s method-set facts `ErrorStringIsError` and
  `DeadlineExceededIsError` (its initialization needs them). The **length bound** `n < 2^63`:
  `CounterClock`'s spec takes `receiptBound GF ≤ 2^63` (time receipts bound the `atomic.Int64`
  the clock increments), and `goose_adequacy`'s receipt bound is `N = n + 1`. **No `NaInvG`
  assumption**: the bundle `counterGF` (the register's slots, plus iris-lean's `NaInvF` at slot
  11) provides the instance concretely.
- **Proof.** `goose_adequacy` at the disk FFI with `T = n + 2` (`realThreadsBelow_of_one`,
  `Proof/runtime/Threads.lean`, shared with the register's and putget's adequacy), the
  package-init table of the 16 packages the counter reaches, the counter's `wp_initialize'`, and
  `counter.wp_Main` (`Main.wp_proof` from `CounterClock.spec` and `Check.spec`, linked in
  `counter/Link.lean` through `etc/link-lean-first-lintest-counter.txt`; the clock's invariant
  at `counterClockN`, apart from `lintestN`; `r = Ok` since the timeout is 0 refutes the panic
  branch).
- **`context.isClosedchanInit`** (a Perennial gap). Porcupine's specs take it
  (`WithCancel(Background())` needs `closedchan` closed, an invariant), but Perennial's
  `context.wp_initialize'` does not return it (its proof closes `closedchan` and drops the
  channel's state) and `context`'s `isPkgInit` does not contain it, so no package's
  initialization spec can give it. `Proof/github_com/anishathalye/porcupine/Init.lean` proves
  `context`'s initialization again (`context_wp_initialize'_closedchan`: Perennial's proof plus
  the invariant `inv closedchanN (ownChan γ (Closed []))`), at a `get_is_pkg_init` whose entries
  for `context` and the packages importing it (porcupine, lintest, the counter) are
  `isPkgInit _ ∗ isClosedchanInit` (so a second initialization, from the map, gives it too), and
  porcupine's, lintest's (`lintest/Init.lean`) and the counter's (`counter/Init.lean`)
  initializations on it. `Main.spec` takes the fact; the adequacy proof gets it from the
  initialization, with no assumption (putget's theorem takes it as the marked Prop
  `ClosedchanFromContextInit` instead). **The right fix is in Perennial**: put
  `isClosedchanInit` in `context`'s `isPkgInit` (its `isInit` is at any `HasLC`,
  `isClosedchanInit` at `HasLC.hasLC`); then no spec takes it and the re-proof goes.
- **`#print axioms counter_adequate`**: 46. Lean's three; 42 data axioms of `Code/` (opaque
  types of `fmt`, `strings`, `sync` with their `underlying`/`zero_val`, `internal/synctest`'s
  three constants, `errors.errorType.init` and 17 `time` package-variable initializers); and
  `sorryAx`, from Perennial's `time.wp_initialize'` and `errors.wp_initialize'` (package
  initializers that run opaque initializers; the register's theorem has them too). No axiom or
  `sorry` of this repository: `counter.wp_Main`, `porcupine.wp_CheckOperationsVerbose`,
  `lintest.wp_Run` and `wp_CheckCounterClock` reach no `sorryAx`.

# Initialization, Perennial and the trust base

In status-history.md: "Item 8: package initialization", "The TCB and verified-code scripts" (CLAUDE.md describes them now), the Perennial pin moves before `lean` was followed, the axiom audit's stages (B1-B4b), "Sorry-free (2026-10-09)" (sorries came back later), the standard-library axioms.

## The FIFO scheduler proved (2026-10-22, branch `fifo-sched`)

`pkg/v3/schedule`'s `fifo` (mvcc's compaction jobs, the server's apply jobs) translated with its
body (`Code/go_etcd_io/etcd/pkg/v3/schedule.toml`: `NewFIFOScheduler`, `Schedule`, `Stop`, the
worker `run` and `executeJob`; `Pending`/`Scheduled`/`Finished`/`WaitFinish` names only, unused)
and proved against the existing contracts (`isFifo`, the FIFO chain of saved postconditions,
`Proof/go_etcd_io/etcd/pkg/v3/schedule/Defs.lean`, "The `fifo` scheduler"): the lock invariant
holds the pending jobs' resources, the queue's other half (`schedQueue` is now half the
authority), the baton (the last tracked job's `Post`) and the worker's state; `f.resume` and
`f.donec` are in invariants, closed only by the worker once stopped; the context's `PDone` is the
`stopped` flag, which `Stop` sets before cancelling it. `Scheduler.Schedule`/`Stop` are proved from
`(*fifo)`'s. Statements unchanged except `isFifo`'s definition (it now carries the `*fifo`'s facts
at the later-credit instance; `isFifoOf`). `verify.Assert` (an existing axiom) now reaches the
`mvcc` collection.

- **mvcc's `store.Close` and `store.HashStorage`** translated (`mvcc.toml`) and proved: `Close`
  closes `stopc` with the closer's right and stops the scheduler with its stop token and the
  compaction queue's scheduler queue (`storeCloser`), both read through the closer's field share;
  `HashStorage` reads `s.hashes` (`isStore`).
- **Trust base**: 543 → 538 axioms (`NewFIFOScheduler`, `Scheduler.Schedule`, `Scheduler.Stop`,
  `store.Close`, `store.HashStorage` gone), 0 sorries; collections updated.
- **v2stats** (the same pass, the server's statistics): `NewLeaderStats` translated and proved
  (over zap's `NewNop`), 538 → 537 axioms. `NewServerStats`, `ServerStats.BecomeLeader` and
  `ServerStats.RecvAppendReq` stay trust-boundary axioms: `serverStats` has an anonymous struct
  field (`LeaderInfo`), which Goose does not translate, so the type is axiomatized. Proving them
  would take a fork commit naming that struct (or Goose support for anonymous structs), the rate
  queue's ring-buffer invariant, and `isServerStats` threaded through the server's invariants
  (decided 2026-10-22: not now; statistics no result depends on).
- **A Perennial gap**: `context.WithCancel`'s specs do not say the cancel function is not `nil`,
  which `Schedule`'s panic check needs; worked around by a local copy
  (`schedule/WithCancel.lean`), `notes/perennial-changes.md`.
## Perennial idioms: the watch client's three workarounds upstreamed (2026-10-22, branch `perennial-idioms`)

- **The Perennial pin was `537c426e0`** (since `f97c83add`, "dedup-pin"; Perennial `lean`: the three idioms, landed 2026-10-22,
  on `a39a3d14c`).
- **What moved to Perennial** (each general, no etcd names; `notes/perennial-changes.md`):
  - the synchronous SPSC channel: `Proof/go_etcd_io/etcd/client/v3/SyncSpsc.lean` deleted, its
    definitions and lemmas now Perennial's `Idioms/SyncSpsc.lean` (same names, in `Perennial`;
    `flagsOk` is `sspscFlagsOk`); `InvWatch.lean` and `WatchRecon.lean` import it;
  - the thread-token join: `InvWcJoin.lean`'s local join (`WcjNames`, `wcjInv`, `isWcj`,
    `wcjAdder`, `wcjDone`, `wcjDoneB`, `wcj_init`'s body, `wcjAdder_wand`, `wp_wcj_Add`/`Done`/
    `Wait`) deleted for `sync.tokJoin` at `wcjN` with the receipt `wcjL γS` (a running token of
    the stream's wait group); what stays is etcd's: the lending law `wcj_law` (the borrowed slots'
    tokens are in the stream's counter invariant), `wcj_init`, `wp_wgsWg_Add_wcj` (now through
    `lend_acc`), `wp_wcj_fork` (through `unlend_acc`) and the shared adder (`wgsWgShared`);
  - `wp_fork_tok_upd`: the local copy deleted, Perennial's used.
- **Proofs.** `waitCancelSubstreams` re-proved mechanically (the join's specs renamed);
  `newWatchClient`, `run`, `serveSubstream` and the rest unchanged. No statement of a closed
  theorem changed (every `Results.lean`'s `theorem ... :=` headers identical); the trust base
  unchanged.

## Clean-up: the watch client's joins, the one-attempt client, the init variants (2026-10-22, branch `cleanup`)

- **The watch client's proofs joined again** (proof-perf, as lean `7617c74d89`/`b9234c174f` did for
  the versions before D25). `watchGRPCStream.closeSubstream`: the removal from `substreams`/`resuming`
  was verified 17 times (the `outc`-nil case twice, the live case's three ways out of the `select`
  times five ways of closing); the `if ws.outc != nil { select }` is joined (`wp_join ... at next`)
  over its four ways, the close-or-fork `if` over its ways, so the removal is verified once and the
  macros `close_tail`/`close_rest` are gone. `watchGRPCStream.run`: the seven `if err := Send(..);
  err != nil { log }` statements joined in frame mode (the next iteration verified once), the
  substream-closing loop bound to its invariant only (`wp_join at (doFor ..) with [IH2]`), the
  unused-variables linter off for the theorem. CPU (user+sys, `lake env lean`, quiet machine):
  closeSubstream 52.2s -> 6.6s, run 148.0s -> 131.2s. Fingerprint unchanged.
- **The one-attempt client machinery deleted** (D31's follow-up; `notes/decisions.md` D31, "Done").
  Deleted: `clientKVOnce`, `kvOnce`, `isEtcdConn1`, `etcdInterceptorOk1`, `AttemptMode.one` (and
  `modePre`'s case), `clientKVOnce_api`; the one-attempt disjunct of `reqPre`, `kvReqPre`,
  `txnReqPre`, `putAuOk`, `txnAuOk`; `writeOnce`/`clientWriteOnce`/`txnWriteOnce` are now the
  refusal-free case alone (pure); the `MaxUnaryRetries' = 1` clauses of `New.spec`, `newClient.spec`,
  `Client.dial(WithBalancer).spec`, `Client.dialSetupOpts.spec`, the retry-bound clause of
  `Client.unaryClientInterceptor.spec`, `NewKV.spec`'s `kvOnce` clause; `etcdInterceptorOkM_split`
  over two modes. No axiom mentioned the one-attempt configuration (the interceptor, `dial` and
  `New` are proved), so the trust base is unchanged (543 axioms, 2 sorries, every collection). The
  examples' closed theorems' statements and their definitions are unchanged (fingerprint); the
  client results `client_put_end_to_end`, `client_delete_end_to_end`, `client_txn_end_to_end`,
  `putAuOk_of_box`, `txnAuOk_of_box` keep their text but `putAuOk`/`txnAuOk` lost the one-attempt
  disjunct (their update is persistent only; the at-most-once write is `Failover.lean`'s), and
  `AttemptMode` lost `.one` (reached through `isEtcdConn` by most client/cache/recipes results,
  which use `.any`/`.write` only: their meaning is unchanged). Not done: the retry-bound tracking
  (`optApplyMax`'s bound, `maxAfter`, `retryOptsMax`'s bound, D21 M6) is now used by no result's
  conclusion and could go too (`withMax`, `withBackoff`, `reuseOrNewWithCallOptions` specs).
- **The init variants the init facts made redundant, removed** (the "Init facts" follow-up).
  `etc/gen-init.py`'s `CLOSEDCHAN` variant is gone (`gen_cc`, `lb_cc`, `CC_*`, the re-proof of
  `context`'s initialization `context_wp_initialize'_closedchan`, `PorcupineInitTable`): porcupine,
  lintest and the counter are generated in the ordinary form. kv joins `ROOTS`, so
  `examples/raft/kv/Init.lean` is generated (its hand-written re-proof of raft's initialization,
  `go_etcd_io.raft.v3.wp_initialize'_closedchan` with `CCInitTable`/`KVInitTable`, is gone), and kv
  and the counter join `PROGRAMS` (new generated `kv/PkgTable.lean`, `lintest/counter/PkgTable.lean`).
  Their adequacy proofs take the generated table and get `context.isClosedchanInit`, which their
  `Main.spec`s still take, from `context`'s `isPkgInit` (`context.isClosedchanInit_of_init`,
  `iPkgInit`); `RaftWitness/`'s `kvwitness/Init.lean` (hand-written: the part is not generated) is
  the ordinary form too, its adequacy at a plain table. Regenerated files that changed:
  `Proof/github_com/anishathalye/porcupine/Init.lean`, `examples/lib/lintest/Init.lean`,
  `examples/lib/lintest/counter/Init.lean`, `examples/raft/kv/Init.lean` (now generated), the new
  `examples/raft/kv/PkgTable.lean` and `examples/lib/lintest/counter/PkgTable.lean`, and the part's copies
  `RaftWitness/Proof/github_com/anishathalye/porcupine/Init.lean`,
  `RaftWitness/.../examples/lintest/Init.lean`. Closed theorems unchanged (fingerprint identical);
  trust base unchanged.

## `kvHasher` translated: no sorry left (2026-10-22, branch `kvhasher`)

The last two `sorry`s, `mvcc.kvHasher.kvHasher_typed_pointsto` and `kvHasher_into_val_typed`,
were the generated instances of an axiomatized type: `kvHasher` (`server/storage/mvcc/hash.go`)
has a field `hash hash.Hash32`, and Perennial does not translate the standard-library package
`hash`, nor did mvcc's configuration import it, so Goose declared `kvHasher` (`axiom kvHasher :
Type`, `axiom kvHasher.underlying`) and proofgen sorried its instances. Fix, as for
`encoding/hex`: `hash` translated types-only in this repository (`Code/hash.toml`; `etc/goose.py`:
`-lean-root hash=`, the package, the owned output; its interfaces `Hash`, `Hash32`, `Hash64`,
`Cloner`, `XOF` over Perennial's `io`) and `hash` among mvcc's imports, so Goose translates
`kvHasher` as a struct with generated, proved instances. `hash`'s `isPkgInit` (`True`) is in
mvcc's `Base.lean`, its `Init.lean` generated (`etc/gen-init.py`; mvcc's `Init.lean` and the
examples' `PkgTable.lean`s regenerated, one hypothesis index in mvcc's `SPECIAL` moved). No proof
changed: the compaction job holds the hasher as `h ↦ hv` with the opaque `kvHasherOk hv`, which
the struct does not affect. `newKVHasher`, `kvHasher.WriteKeyValue` and `kvHasher.Hash` stay
trust-boundary axioms (`hash/crc32` has no model; `notes/perennial-changes.md`, "Standard
library"). Trust base: 543 axioms, 0 sorries (`etc/tcb-baseline.txt`; collections `mvcc`,
`mvcc-compaction` updated).

## Init facts: the three marked hypotheses gone (2026-10-20, branch `init-facts`; Perennial pin `a39a3d14c`)

**The Perennial pin is `a39a3d14c`** (Perennial's `lean`: its `init-facts`, two commits on
`e81f4a6ce`, landed 2026-10-20): `io.isInit` keeps the nine `errors.New` variables
(`errors.newVar X msg`, `io.eof_of_init : isPkgInit io ⊢ errors.newVar EOF "EOF"`), and
`context.isInit` keeps `isClosedchanInit` (`context.isClosedchanInit_of_init`).

- **Theorems** in place of the named Props: `v3rpc.eofVar_of_init [io.Assumptions]
  [ErrorStringLeaf] [context.ErrorStringIsError] : isPkgInit io ⊢ eofVar` (`InvWatch.lean`) and
  `client.eofOk_of_init [ErrorStringLeaf] [ErrorStringNoGRPCStatus] hAs : isPkgInit io ⊢ eofOk`
  (`ErrorsNewOk.lean`); `context.isClosedchanInit_of_init` is Perennial's.
- **Statements**: `etcd_putget_safe`, `etcd_putget3_safe`, `linkv_safe`, `linkv3_safe` lose `HEof`/`HCc`,
  `etcd_watch_safe` also `HEo` (and their `_adequate` theorems); nothing else changes (the classes the
  theorems use were already their hypotheses). The five `Main.spec`s lose
  `EofFromIoInit → ClosedchanFromContextInit →` (watchkv's also `EofOkFromIoInit →`) and take the
  method-set classes `[ErrorStringLeaf] [context.ErrorStringIsError]` instead (watchkv's had
  `ErrorStringLeaf`, adds `context.ErrorStringIsError`). The defs `putget.EofFromIoInit`,
  `putget.ClosedchanFromContextInit`, `putget3.`'s and `watchkv.EofOkFromIoInit` are deleted.
- **Hand-written**: `raft/v3/Init.lean`'s `io_isPkgInit_Discard` takes `io.isInit`'s first
  conjunct. **Generated**: `etc/gen-init.py`'s `context_wp_initialize'_closedchan` builds
  `isPkgInit context` with its new `"#Hcci"` conjunct; regenerated
  `Proof/github_com/anishathalye/porcupine/Init.lean` (the only file that changed).
- **Follow-up** (not done): the `CLOSEDCHAN` variant of `etc/gen-init.py` (porcupine, lintest, the
  counter) and `kv/Init.lean`'s re-proof of raft's initialization are now redundant: the
  packages could be of the ordinary form, the specs that take `isClosedchanInit` getting it from
  `isPkgInit context`. (Done 2026-10-22: "Clean-up: the watch client's joins, the one-attempt
  client, the init variants".)
- **Trust base**: unchanged (`etc/tcb-report.py --check`: 519 axioms, 2 `sorry`s; every collection
  matches): the marked Props were hypotheses, not axioms, and no axiom compensated for them.
- **Gates** (against the Perennial branch): full `lake build`; every `Link.lean` regenerates
  unchanged; `tcb-report.py --check` and every collection; `goose.py --check --perennial`;
  `gen-init.py --check`; `issues-status.py --check`.

## Trusted initializers: six init axioms of the kv adequacy theorem gone (2026-10-20, branch `worktree-issue-statuses`, merged into `lean`)

The kv adequacy theorem's trust base (`etc/tcb-collections/kv.txt`) had ten package-init axioms;
the six on this repository's translations are gone: `raftpb.opaqueInitsOk`/`initFuncsOk`,
protobuf-go `proto.opaqueInitsOk`/`initFuncsOk`, `protoreflect.opaqueInitsOk`,
`internal/impl.opaqueInitsOk` (also gone from putget's, putget3's, linkv's and linkv3's; no
other collection had them). Following Perennial's trusted initializers (`948699d06`), the
untranslated initializers are goose `trusted` declarations with no-op models in the new
`TrustedCode/` (`notes/decisions.md`, "Trusted initializers"): `impl`'s 170 variables and its
`_` assertions, `protoreflect`'s 11 type descriptors, `proto`'s `wireTypes`, three errors and
`init`, raftpb's `file_raft_proto_enumTypes`/`_msgTypes` and `init` (the descriptor's build and
registration); raftpb's `file_raft_proto_goTypes`/`_depIdxs` are translated (slice literals,
`wp_slice_literal` in raft's `Init.lean`). `etc/gen-init.py` steps through a trusted
initializer (`wp_call`) and unfolds a trusted `init.<k>`; `ManualProof/<pkg>.lean` is the empty
module proofgen imports for a package with trusted declarations; `etc/proof_roots.py` and the
TCB report know the two new roots. No proof statement changed: every `wp_initialize'` keeps its
statement (the server's `Init.lean` files are unchanged), and `raftpb.Assumptions` gains
`init.0_unfold`. Gates: `lake build` (5704 jobs), `etc/goose.py --check`, `etc/gen-init.py
--check`, `etc/tcb-report.py --check` and every collection's `--check`.

Left (deferred, the user's choice): `os`'s and `strconv`'s four (`os.opaqueInitsOk`,
`os.initFuncsOk`, `os.Stderr_init`, `strconv.opaqueInitsOk`) are on Perennial's names-only
translations and need a Perennial change (and moving `os`'s fact out of raft's `Base.lean`).

## Perennial: the pin follows `lean` (2026-10-19)

The pin (`lakefile.toml`, `lake-manifest.json`) was Perennial `864598b33`, on branch `lean`.
Perennial's `lean` was reset that day to the tree of its former branch `lean-temp`
(`b0a0fb557`: `a54e1999f` plus `append` reduced to `copy`, `wp_slice_append_fits`,
`wp_slice_append_grow`, `wp_slice_append_dfrac`/`_undo` re-proved on them, and Go's in-place
deletion `wp_slice_delete_range`, `wp_slice_delete`, which replaced this repository's
`Proof/Lib/Slice.lean`), by a merge commit whose second parent is `b0a0fb557`; `lean-temp`
was then deleted. The files are those of the previous pin, so nothing here changes.

The 62 commits `lean` had gained past `a54e1999f` (Goose's evaluation-order translation,
byte-addressed memory and package `unsafe`, ...) remain in its history, ending at
`b09644c20`, but their changes are undone. Their translator rejected raft (`raft.go:1098`, an
empty `case` clause holding only a comment becomes an unsupported `*ast.EmptyStmt`), so
bringing any of them back is a project of its own. Perennial changes this repository needs
go on branches off Perennial's `lean` (`CLAUDE.md`, "Changes to Perennial").

The pin has since moved to `8d53c9e0d` (2026-10-19), which adds the facts of this repository's
former `Proof/Lib/` (below, "Proof/Lib: the package-independent facts").

The pin has since moved to `be3eb77cc` (2026-10-19): a negative index panics (string and array
index, array index reference), string slicing has a semantics (`StringSemantics.string_slice`),
Goose converts `append(s, x...)`'s and `copy(dst, src)`'s source to the slice's type and
translates a constant call (`unsafe.Sizeof`, ...) as its constant, and a package's `func init()`s
are ordinary functions `init.<k>` (as gc names them), which `initialize'` calls in order by
`FuncResolve`. An untranslated `init` used to be dropped silently by the translator; now it is a
name without a `FuncUnfold`, stuck. What changed here:

* Goose configurations name inits per name: `wait.toml` translates `init.0` (was `init`, which
  no longer matched, leaving `closec`'s initialization out), and `raftpb.toml` and `apply.toml`
  exclude `init.*` (was `!init`, which no longer matched, so their inits were translated).
  `read`'s and `leasing`'s inits are translated as before, now as functions.
* `etc/gen-init.py` steps into a translated `init` (`wp_func_call`, `wp_call`) and gives each
  untranslated one the trust-boundary axiom `<pkg>.initFuncsOk` (it returns: a fact about the
  Go code, like `MustRegister.wp_proof`, since `@! init.<k>` is the semantics' unconstrained
  `functions`); 32 generated files have one. A configuration's steps for variable initializers
  that run last go in `before['$inits']` (emitted before the first `init`), not `$end` or
  `finish` (`etcdserverpb`, `client/v3`, `mvcc`, `read`'s counters). The raft `Init.lean` has the same
  axiom for `os`, `proto` and `raftpb`. Porcupine's `Init.lean`, which proves `context`'s
  initialization again, steps into `context`'s `init.0`, as Perennial's proof now does.
* The negative-index semantics and string slicing needed no proof change.
* Follow-up: with `string_slice`, `authority`'s spec need not be restricted to plain endpoints
  (`plainEndpoint`, "Item 5: client construction").

The pin has since moved to `5fab1f144` (2026-10-19): Perennial's own initializer proofs have no
`sorry` left (`errors`, `crypto/ed25519`, `math`, `math/big`, `time`, `log`, `crypto/rand`).
Goose lets a `trusted` package variable's initializer be a TrustedCode model (`X.init`); the
std packages' variables are translated where goose can (`math`'s tables, `math/big`'s,
`time`'s including `UTC` and `Local`, `log.bufferPool`) and otherwise trusted (no-ops for
`errors.errorType`, `math.useFMA`, `math/big.hasADX`, two `godebug.New` sites, `log.std`,
`log`'s `init`; a value of Go's dynamic type for `crypto/rand.Reader`); untyped float
negation got a semantics rule. Five of those models are graded REWORK by Perennial's
trusted-base review and accepted for now (Perennial `README.md`, "Trusted package-variable
initializers"). What changed here:

* `time`, `log`, `math/big` and `crypto/rand` now import `errors`, `sync`, `errors` and `io`,
  so `putget/PkgTable.lean` (`etc/gen-init.py`) has four new dependency facts; the
  translations, every `Link.lean` and every proof are unchanged.
* The six Perennial `sorry`s are gone from the trust base: `etc/tcb-baseline.txt` (521 axioms,
  2 `sorry`s, both this repository's), and the `putget` (463 axioms) and `register` (24 axioms)
  collections, which now have no `sorry`. No axiom was added.
* `#print axioms`, counting what the collections leave out (generated declarations of
  untranslated types and values, Perennial's): `register_adequate` and `register_cluster_safe`
  rest on 539 axioms (3 Lean standard, the 24 of the collection, 429 generated here, 83
  generated in Perennial); `etcd_putget_safe` on 3308 (3 Lean standard, the 463 of the collection,
  2627 generated here, 210 generated in Perennial, and Perennial's 5 trusted specs
  `errors.As`, `time.Now`, `time.NewTimer`, `Timer.Reset`, `Timer.Stop`). None reaches
  `sorryAx`.

Dropped for now (2026-10-19), kept on branches: the method-set semantics, `log.New`'s
translation and the register's adequacy without semantic premises (Perennial
`lean-temp-method-sets`, `7b576e562`, branched from the former `lean-temp`; etcd-grove `adequacy-clean`, which pins it; the same
fix on top of `lean`: Perennial `method-sets`, `e65eff1cc`). Its trusted-base review found an
open BLOCK: the predeclared `error` is the reducible literal `interface{ Error() string }`,
which Go distinguishes from it, so with method sets the model decides some type assertions
`true` where Go says `false` (fix: make `error` a named type); also that local types of
generic functions share one descriptor across instantiations (pre-existing in Goose).


The pin has since moved to `edcadb1e5` (2026-10-27), past Perennial's uniform function results
(`2b17d5f09`: every function's results are variables, `$res0`, ... or their names, allocated
before the body; a `return` stores into them and the function reads them after its deferred
functions, so a deferred function assigning a named result changes the result, as in Go), range
over functions (`caa9d07ee`, with `iter`'s package-init proof) and range over strings. The
translations were regenerated; project `k8s-apiserver` no longer translates `iter` into the empty
root (`Code/iter`, `GeneratedProof/iter`, `Proof/iter/Init` deleted): Perennial's `iter`
(`Perennial.Code.iter`, the same declarations plus `goexitPanicValue`'s initializer) is the one
imported, so the trust-boundary axiom `Perennial.iter.opaqueInitsOk` is gone (`etc/tcb-baseline.txt`, `etc/tcb-collections/k8setcd3.txt`). 411 proof modules needed adjusting, all in their tactics (no theorem statement,
spec or `Spec/` file changed, no `sorry` or axiom added): a `wp_auto` where the result variables
are allocated (before `wp_with_defer`, `wp_func_lits`, a first `wp_apply`), the returned
allocation `&T{...}` taken as `«$r0»` (`irename «$r0» => H; generalize «$r0_ptr» = x at *`) in
place of a `wp_alloc`, `iapply wp_fupd` early where an `imod`/`ipersist` follows the last program
step, and the result points-to `«$res0»` carried through frames, loop invariants and `wp_join`
postconditions. Two proof-local copies of translated code were re-copied from the new
translation: `tracker/Config__Clone.lean`'s `cloneMapBody` (both raft trees) and
`etcdserverpb/UnaryHandlerLemmas.lean`'s `unaryHandlerImpl` (whose `wp_unaryHandler` proof went
through unchanged). During the repair, `etc/lean-check.py`'s shared server hung twice under eight
concurrent clients (`notes/perennial-changes.md`, "Tooling: incremental proof checks").

The pin has since moved to `f90eafd53` (2026-12-12, from `4905c17aa`; `f7f22b5e0` plus a proved `fmt.Errorf.spec_bytes`): goose's type-switch default
clause allocates its variable (#733; 15 regenerated files: etcd's `v3rpc`, `txn`, `storage`,
prometheus, gods, zapcore, grpc, k8s, `os`, Hraft, `Net`'s `net/http`, Rabia's zerolog), per-iteration
loop variables only for go ≥ 1.22 files (#734; no change here), `KeyLiteralValue` map keys (#735),
`pkgIdent` in `initialize'` (#736), `go.comparable` (#737); package `unsafe` in
`Golang/Defn/Unsafe.lean` with `unsafe.Slice` over `sliceOf` (stuck past `maxAddr`, #738), so the
proofs that stepped `InternalUnsafeSlice` apply `wp_unsafe_slice` (`unix/Mmap`, `os/CrashSt{,IL}Spec`,
bbolt's `Page__{Branch,Leaf}PageElements`, `Page__FreelistPageIds`, `UnsafeByteSlice`, freelist
`shared__Write`); and the etcd-grove#93 lemma sets, whose local copies here were deleted
(`notes/perennial-changes.md`, the entries marked done 2026-12-12). `isParentCtx` is now
`nilDoneCtx ∨ isContext` (three call sites use `isParentCtx_background`), and Perennial's `ctxBg`
(which also admits `TODO()`) replaced `Net/Proof/context/CtxBg.lean`: the interim axiom
`context.WithCancel.wp_proofValBg` is now a theorem from `context.wp_WithCancel_ctxBg`.
## The wait-group counter and thread tokens (2026-10-10)

Perennial `105fb79f5` (merged into `lean`) reverts `614fa61d3`: `WaitGroup.Add` is
Goose's translation again and `WaitGroup.wp_Add` asks its caller to bound the new counter by
`2^31` (two `Add(1 << 30)` calls panic in Go, so the overflow was reachable and must not be
assumed). The bound is discharged with Perennial's **thread tokens** (`GooseLang/Threads.lean`;
`docs/PERENNIAL_PROOF_REFERENCE.md`, "Thread tokens"): the trusted semantics counts the live
threads (`GlobalState.threads`; `Fork e` spawns `e ;; ThreadExit`), the bounded layer has a
thread fuel next to the step fuel, and `threadToks n ⊢ n < threadBound GF` for a bound `T`
fixed at adequacy time (`goose_adequacy N T`, about executions along which fewer than `T` threads
are live). `Fork` hands the forking thread a token (`wp_fork_tok`, `wp_fork_tok_self`,
`wp_fork_tok_body`) and the forked thread returns one at its exit.

- **`cacheWgInv`** (`InvCache.lean`): the counter is `k + d`; `k` goroutines (`cacheWgRunning`,
  `γwr`) have their **thread token deposited** in the invariant (`threadToks k`), `d` goroutines
  (`cacheWgRunningOwed`, `γwo`) keep their own token and spent a capacity (`cacheWgOwedCap`,
  `γwc`; `cacheWgOwedMax = 3`: the resync loop, the watch loop, the progress requestor, for the
  cache's lifetime). `k` tokens give `k < threadBound GF`, so the counter is below
  `threadBound GF + 3`; **`New` assumes `threadBound GF + cacheWgOwedMax ≤ 2^31`** (a pure
  premise of `New.spec`/`newCache.spec`, kept in `isCacheFields` as `%Hthreads`): fewer than
  `2^31 - 3` threads are live at once. The `cacheWgBudget` slots are unchanged.
- **Who deposits.** The watch loop (`getWatchLoop`, `getWatch`, `watch`: `cacheWgLoopRunning`,
  its owed running token and its own thread token) deposits its token at each iteration's
  `Add(1)` (`wp_cacheWg_AddRunning`) and gets a fresh one at the `go` statement
  (`wp_fork_tok_self`); the iteration's goroutine exits with the token its deferred `Done`
  returns (`wp_cacheWg_Done`). `Watch` (`threadTok` in and out of its spec) does the same with a
  budget slot (`wp_cacheWg_Add`). `NewDemux`'s slot protocol and `newCache`'s `Add(2)` start the
  three owed goroutines (`wp_cacheWg_AddOwed`, `wp_cacheWg_Add2`; `wp_cacheWg_DoneOwed` returns
  the capacity); `New`'s spec needs no token of its own.
- **Changed statements**: `New`, `newCache` (the thread-bound premise), `Watch` (`threadTok`),
  `watch`, `getWatch`, `getWatchLoop` (`cacheWgLoopRunning` for `cacheWgRunning`). `Close` and
  the delivery theorem are unchanged.
- **Trust base**: the model assumption is gone from Perennial's trusted code; what replaces it is
  the semantic thread count and thread fuel (Perennial's `Lang.lean`, `BoundedLang.lean`,
  `Threads.lean`, `Lifting.lean`, `Adequacy.lean`; see Perennial's README) and the adequacy
  hypothesis `RealThreadsBelow T`, instantiated here by `New`'s premise. `etc/tcb-report.py
  --check` is unchanged (the premise is a hypothesis of a spec, not an axiom).

# Build

In status-history.md: "Build performance (2026-10-12, branch `proof-perf`)", "Parallel elaboration and tactic state".

## Checking proofs while editing them (2026-10-26, branch `worktree-proof-perf`)

The edit-check loop, not the full build: `etc/lean-check.py` (CLAUDE.md, "Checking a proof
while editing it") checks files through a Lean server kept running with the files open, so an
edit re-runs the tactics from the edit on instead of the whole file. Findings (measured on a
machine at load 10 to 110, so in CPU time of the server's process where it matters):

- Tactic snapshots are reused in this repository's proofs (`trace.Elab.reuse`: reuse stops at the
  edited tactic), Iris tactics and `set_option ... in` included. What an edit still costs is
  the work done once per declaration when its proof is complete: instantiating the proof term,
  sharing, the kernel, the linters, and the server's own processing of the proof's info tree.
  It grows with the proof: 11s for `lessor.sendKeepAliveLoop` (250 lines; 6.4s kernel), 31s
  profiled of 53s for `watchGRPCStream.serveSubstream` (760 lines; 18s kernel, 0.4s tactics),
  about 220s wall for `watchGRPCStream.run` (3368 lines, about its fresh time).
- `--fast` (no kernel check, no whole-proof linters) halves it: serveSubstream 53 to 24s,
  run 100s (CPU). `--split` (`Proof/AbstractBullets.lean`: a long `·` block proved as an
  auxiliary theorem when it ends, so that its instantiation and kernel check are part of the
  snapshot) halves it again for the longest proof (run 100 to 54s with `--fast`) and does little
  for the 760-line one. The first version made fresh elaboration 20-50% slower; the cause was the
  fresh goal's type not being instantiated (every tactic of the block re-instantiated it); with
  it instantiated, a fresh elaboration without the auxiliary theorems costs what the plain one
  does (100 vs 104s); with them, the measurements are too noisy to say (131s at load 72).
  Not enabled in `lake build`: no proof imports `Proof/AbstractBullets.lean`.
- A proof edited in an imported module does not make its importers stale (Lake compares the
  imported module's public `.olean`, which holds no proof bodies): `InvReadylog` with a proof
  edited and lines inserted left its 60 importers up to date. Only statements and definitions
  cascade.
- Tried and not the cause of the slow re-checks of the longest proof: `set_option ... in`
  (three nested), `module`/`@[expose]` sections, `·` and `cases ... with` alternatives (all
  reuse; re-check after an edit 0.2s on probes).

Open: the remaining floor of the longest proofs with `--fast --split` (50s for run) is mostly
outside Lean's profiler (the profiled declaration-level work of serveSubstream with `--fast` is
15 of 30s); splitting such proofs into lemmas is the remaining remedy. Perennial could host
`lean-check.py` and `AbstractBullets` (`notes/perennial-changes.md`).

Open (2026-10-26, found during the Perennial bump to `f73703285`): `lean-check` is not safe beside a
`lake build` in the same worktree. When a checked file's import has changed, the server rebuilds
it with its own Lake run, which rewrites that module's `.olean` in `.lake/build` while the full
build is reading it: about 25 modules of the full build that imported it (all of
`rafthttp`, through `Proof/encoding/binary/Defs.lean`) failed at once with `failed to open file
'.../Defs.olean': No such file or directory`, artifacts of the race, not proof failures (the
next build built them). Until it is fixed, check only files whose imports are unchanged (an edit
to a proof body is fine) while a full build runs, or wait for the build. Ways to fix it: take a
lock that both `lean-check` and `etc/timed-build.py`/`lake build` respect (Lake has none of its
own), so that the server's rebuild waits for the build or vice versa; or have `lean-check` detect
a running `lake build` in the worktree and refuse (or only elaborate against the `.olean`s as
they are, reporting the stale imports instead of rebuilding them).

## Parallel crash proofs (#92, 2026-12-16, branch `codex1-ladder/2026-12-16`)

On `65874e73999` the fresh and restart server constructors waited for the entire incoming
snapshot proof. They now import the rows they use directly. WAL recovery and the restart
caller share backend predicates. The walk takes the store operations as hypotheses, the
apply loop takes the snapshot law, and short proofs supply the concrete implementations.
The remaining long step is `NewServer.wp_proofFreshGuarded`.

On the 192-core VM, two simultaneous builds of `dist.crash.m1.Results` with dependencies
cached and the `m1/*Linked` modules forced to recompile by distinct trailing comments took
6m38s before and 4m32s after (12m36s and 12m33s CPU). The critical path went from
27 compiles in 6m28s to 19 in 4m24s. An earlier pair under heavier load
took 8m07s and 6m01s respectively (16m25s and 18m57s CPU).

Full cold builds with `etc/timed-build.py` took 27m30s and 47m21s (23h56m and 27h27m CPU).
The second shared the VM with five other builds for much of its run. Average CPU
share per compile fell from 101% to 25%. The longest full import chain took 25m33s and
43m55s respectively, with 27 and 11 `m1/*Linked` modules on it.
Using the first run's module times for both import graphs gives a longest chain of
25m33s before and 20m45s after. This estimate charges the old walk and apply times to
their new cores, plus measured times for the new modules and final specializations.
The proof fingerprint matched, including every root theorem, reachable definition and axiom.

## Build performance (2026-12-31, branch `perf/2026-12-31`)

The branch is off lean `2936070cedb` (Perennial `8054856292e`). Base: a cold `etc/timed-build.py` on the VM (40 jobs, artifact cache off, the root and every package cleaned, VM otherwise idle): **31m15s wall, 17h31m CPU**, 43637 modules; the longest import chain 14m21s, and the build still ends in the crash `NewServer*` tail (`NewServerRestartGuardedLinked` starts at 28:11). Against 12-29's base (`d24d85fc3e8`), the landings since (the axiom retirements, the downgrade workload) added no slow module; the two that grew most are the target below (`fbf573dd9b5`, QuePaxa's exact-order marshal: 76s -> 116s and 50s -> 76s).

### The change

QuePaxa's `ProposerMessage.PbModelAppend` and `ProposerMessage_Proposal.PbModelAppend` split on each optional field (`all_goals wp_if_destruct`) and never joined, so every case re-proved the rest of the function: 16 copies of `ProposerMessage`'s element loop, 8 of `Proposal`'s two loops (`trace.profiler`: no failed search, all successful stepping). Each field's `if` is now joined, `wp_join R at next`, at the bytes so far (`qpPmB2`, `qpPmPreB`, `qpPmPropPreB`, the normal forms the proofs already used); a case takes the buffer, the receiver and the field it reads. In `ProposerMessage`'s `wp_proofFail` and `wp_proofExact` the `Proposal` field's cases return early, so `S` is joined in each of its two cases instead (`all_goals wp_join`, cases told apart by `fail_if_success iclear HΦ`).

| module (VM, `lean -j4`, user+sys, three rounds side by side) | before | after |
|---|---|---|
| `ProposerMessage__PbModelAppend` | 98.4-99.8s, 4.3 GB | 15.1-15.3s, 1.9 GB |
| `ProposerMessage_Proposal__PbModelAppend` | 63.3-64.3s, 3.3 GB | 10.9-11.0s, 1.7 GB |

A cold rebuild of the result, same shape: **31m13s wall, 17h27m CPU** (-198s of compile CPU by the per-module records; the two modules 116.1s -> 18.2s and 76.2s -> 13.1s in the build). Wall unchanged: they are not on the long chain. `fingerprint.py --diff` of the base and the result: 0 lines differ (166655); `check.py`: 0 FAIL.

### Left

- **The same pattern, 117 more modules, 887s of CPU:** proof modules with two or more top-level `all_goals wp_if_destruct` and no `wp_join` (most of the hand-written `PbModelAppend`/`PbModelSize`/`PbModelMergeFrom` codec proofs of `etcdserverpb`, `mvccpb` and QuePaxa; `KeyValue.PbModelMergeFrom` 35s, `LeaseTimeToLiveResponse.PbModelAppend` 34s, `maintenanceServer.Status` 33s, `LeaseGrantResponse.PbModelAppend` 28s with 9 splits). Each is a mechanical rewrite like today's; a field whose case returns early (a sub-message's error) is joined per case. The generated ones (`pb37-h-irr6/py/gen_*.py`) already join.
- `storage.newBackend` (92s): 27 paths through three `if`s that set `bcfg`'s fields, plus 16s of failed `repeat'` steps at the stuck `backend.New`; a join needs `bcfg`'s value after each `if` as `R`.

## Build performance (2026-12-30, branch `perf/2026-12-30`)

The branch is off lean `6b6ed27475a` (12-29's perf branch, landed this morning with `etc/land.sh`, gates on the VM). Base: no new cold build. `lean` is 12-29's base `d24d85fc3e8` plus 12-29's two proofs, so 12-29's cold build (**31m26s wall, 17h32m CPU**, longest chain 14m24s) stands, less those two modules' ~337s of CPU; its VM sync dir was reused (`lake build --no-build`: all up to date).

### The change

Yesterday's lever, wasted tactic search, looked for in the 55 slowest proof modules of the base build that are not generated, not linking, not in the crash `NewServer*` tail and not changed on a branch active since 12-27: each under `trace.profiler` (threshold 300ms) on the VM, summing the outermost failed tactic steps. Little is left: 24s in `storage.newBackend` (its `repeat'` loop's alternatives failing once on each path stuck at `backend.New`, after 12-16's fix), 13s in epaxos `Replica.handlePrepareReply`, under 3s in every other module.

`handlePrepareReply`'s two record splits ran `refine ⟨?_, ...⟩ <;> first | trivial | rfl | ...`, and `trivial` failed slowly (about 0.9s each, in its `decide`) on the components `rfl`, `assumption` or the `exact` close. `trivial` now goes last: 39.7/39.3/39.6s -> 29.2/29.2/28.9s user+sys (`lean -j4`, the module's setup, A and B side by side, three rounds), peak memory unchanged. About 10s of CPU per build; the module is not on a long chain. `fingerprint.py --diff` against 12-29's result: no line differs; `check.py`: 0 FAIL.

### Also found

- **The slow modules' time is stepping, not search.** Vr's `jencAny.wp_proofPayload` spends 11 `wp_auto`s of 5-6s each walking the generated type switch's ~30 failed cases (one per message type); `InternalRaftRequest.PbModelDecodeField` is ~70 bullets of 1-3s each, none dominant. A faster type-switch step would be Perennial's (`wp_auto`), not a proof change here.
- **Kernel time in a structure:** Hraft's `ApiRcvLaws` (both copies: antithesis and hraftnet) takes 20-23s in the kernel, as a `structure` declaration of 18 fields. Statement vocabulary (`apiRcv` takes it), so left as is.
- **Gates on the VM need a `.git`:** with a git dir made from a bundle of the branch in the sync dir, every gate passes there but `models/internal/pbv1test` (the VM's Go module cache lacks `go.etcd.io/etcd/api/v3 v3.7.4`, and the test runs with `GOPROXY=off`), which passes locally.

## Build performance (2026-12-29, branch `perf/2026-12-29`)

The branch is off lean `d24d85fc3e8` (Perennial `6f0616c0b`). Base: a cold `etc/timed-build.py` on the VM (40 jobs, artifact cache off, a fresh sync dir), VM load low: **31m26s wall, 17h32m CPU**, 43567 modules; the longest import chain is 14m24s, and the build still ends in the crash `NewServer*` tail (`NewServerRestartGuardedLinked` starts at 28:22).

### The change

The slowest module of the build was `etcdserverpb.loggableValueCompare__PbModelCompactText` (3m25s), and the sixth `loggablePutRequest__PbModelCompactText` (2m23s), both landed on 12-28 (not linked yet). After each field's `wp_join`, `all_goals try (iunfold compactBuf at Hb ... repeat any_goals first | ... ; done)` ran on the join's continuation as well as on its branches. There it stepped through the rest of the function, branching at every `if`, until `done` failed and `try` undid it: 190 of `loggableValueCompare`'s 205 seconds (`trace.profiler`), and 134s of IPM typeclass inference. The proof also ran close to its `maxHeartbeats 4000000` (under `trace.profiler` it ran out). A `fail_if_success iclear HΦ` guard (the continuation is the goal holding `HΦ`) keeps the loop to the branches. The `wp_auto`/`wp_if_destruct` alternatives that only the continuation reached go (the unreachable-tactic linter flags them once the guard is in).

| module (VM, `lean -j4`, user) | before | after |
|---|---|---|
| `loggableValueCompare__PbModelCompactText` | 205.9s, 4.4 GB | 7.5s, 1.6 GB |
| `loggablePutRequest__PbModelCompactText` | 142.7s, 3.4 GB | 4.2s, 1.5 GB |

About 337s of CPU per build (0.5%). Wall: the two ran at minutes 7.6-11 of the base build, where all 40 slots are busy, so a few seconds at most; no cold rebuild of the result was run to measure it (below the VM's noise). `fingerprint.py --diff` of the base and the result: 0 lines differ (166131); `check.py`: 0 FAIL.

### Also found

- **Perennial's automation is already native.** 12-28's lead (precompile Iris's and Perennial's tactic modules) was done in Perennial on 11-24: the library `PerennialMeta` (`precompileModules`, `etc/meta-lib.py`) holds its tactic modules and their closure, and its shared library links Iris's, Batteries' and Qq's, which Lake builds natively too. Every module here loads them as plugins (its `.setup.json`).
- **The interpreter is not the per-module floor.** On the VM, `-Dprofiler` of `Spec/strings/Join` (it imports raft's `InvStorage`): 0.38s user and 0.25s system, of which import 330ms and interpretation 3.5ms (`Spec/strings/Contains`: 261ms and 3.3ms). The floor is importing: 1.2 GB of mapped `.olean`s per small module.

### Left

The other slow modules outside the crash tail are generated (the `etcdserverpb` codec proofs by `pb37-h-irr6/py/gen_*.py`, `rpctypes.InitLinked` by `etc/gen-init.py`) or under active change (`etcdserver.NewServer*`, the crash `NewServer*` tail).

## Build performance (2026-12-28, branch `perf/2026-12-28`)

The branch is off lean `8ef14dcf0f2` (Perennial `efe7be682`, which has #776). Base: a cold `etc/timed-build.py` on the VM (40 jobs, artifact cache off, a fresh sync dir), VM load 45-135: **32m11s wall, 17h46m CPU**, 43070 modules. 12-27 measured 29m38s and 16h13m with 557 fewer modules, on a quieter VM. Nothing landed: no proof change was measured faster. This entry records what the build looks like after #776, and what was tried.

### Where the time goes

- **The longest import chain is 14m57s** (16m19s on 12-27). After Perennial's prefix through `math.big`, it runs through mvcc, `apply.AuthStepsX` and `apply.DispatchKVL` (34s), then `NewServerR` (2m40s), the server's `Results`, the client, and the crash tail (`WriterIncomingWalkCoreLinked` 38s, `NewServerRestartGuardedLinked` 2m40s). `EtcdServer.applyEntryNormal` (2m23s) and `DispatchAdmin` (37s) are on chains within 10s of it.
- **The wall time is throughput, not the chain.** The build takes 32 minutes against a 15-minute chain. The observed critical path is mostly waiting for a free slot, and the build ends in the crash `NewServer*` tail (starting at 25:38). Those files changed today, so they were left alone. Shortening a chain module that is not in the tail does not move the wall time.
- **CPU: 42% is the per-module floor.** 37312 modules take under 2s each, 7.4h together. A one-definition Spec module takes 0.33s user and 0.28s sys, at 1.8 GB peak memory, almost all of it importing. System time is 2.56h (14%) of the build, 2.1h of it in those small modules: page faults on the imported `.olean`s. Only Lean or Perennial can change that.
- **About 10-12% of a long proof's CPU is the IR interpreter** (`-Dprofiler`): 24s of `applyEntryNormal`'s 230s, 4.6s of `DispatchKVL`'s 37s, 5.0s of `DispatchAdmin`'s 40s, and 0.14s of the tiny Spec module's 0.6s. The interpreter runs the meta code of Iris and Perennial: tactics, linters, environment extensions' initializers. Neither package is precompiled. Lead, for Perennial and iris-lean: build their tactic modules with `precompileModules` and measure. It needs lakefile changes in the dependencies, so it was not tried here.

### Tried and dropped

- **`set_option abstractBullets 20` in `apply/DispatchKVL` and `apply/DispatchAdmin`**, the two 30-40s modules on the longest chains, neither under active development. Peak memory fell 3.75 -> 3.30 GB and 3.90 -> 3.30 GB. Time, in A/B pairs with the file swapped in place (`lean -j 8`, user seconds):
  - `DispatchKVL`: 45.0/40.5, 37.4/35.0, 36.1/45.1, 48.6/52.8. No gain.
  - `DispatchAdmin`: 57.3/45.7, 39.5/37.0, 88.1/45.8, 49.0/37.9. B is faster in every pair, but the spread comes from the VM's load (135, later 353 on 192 cores). A second series was stopped at load 353.

  Not kept: neither module bounds the wall time, and the gain is a few seconds of CPU at best.
- **Iris's 13 style linters and HeapLang's `freeVars` linter turned off** (`-D...=false`): no change. The tiny Spec module took 0.33s user either way; `DispatchKVL` took 36.0 vs 36.0s and 38.9 vs 38.8s. Their interpreted calls in the profile are not what costs.
- **`applyEntryNormal` split into modules:** not needed. Its two long proofs, `wp_proofOn` (91s) and `wp_proofOnG` (79s), already elaborate in parallel (`Elab.async`): 127s wall, 230s CPU.

## Build performance (2026-12-27, branch `perf/2026-12-27`)

The branch is off lean `a1ea4c0e194`, whose Perennial pin `d185f43b9` brings #774 (the indexed lookup of `let:` runs). Every build here is a cold `etc/timed-build.py` on the VM: 40 jobs, artifact cache off, and the root and its four packages built from scratch.

**Today's base: 29m38s wall, 16h13m CPU**, 42513 modules. On 12-25 it was 38m13s and 19h12m. Not all of that is #774: the VM was quieter (load 1-150 on 12-25), and lean moved by two days. `internal.strconv.initialize` took 4m23s (9m11s on 12-25). It is still the longest step of the critical path, followed by `unicode.Orbit` at 3m48s. The longest import chain, the bound with unlimited cores, is 16m19s.

Target: those two Perennial modules. The fixes are in Perennial, as mit-pdos/perennial#776 (draft, branch `perf-complit-array`, `f96e1adc2`). Nothing in this repository changes: the gain arrives with the pin bump that brings #776.

### The changes (Perennial)

- **`wp_pures` takes an array literal of composite literals in one step.** `pow10Tab` is `[696]uint128{{hi, lo}, ...}`. The tactic stepped it through the literal's `ArraySet` chain, 8558 steps that each re-simplified the rest of the chain. Now `arrayLitLitsPureWp?` evaluates each element on its own (`PureEval`), once per shape of element, and the literal takes one `PureWp` step to the array (`pure_wp_array_lit_lits`, kernel-checked). Anything it cannot handle falls back to the old stepping. Regression test: `ArrayLitLitsTest`. `internal.strconv.initialize`: **263s -> 62s**.
- **`unicode.Orbit`'s 28 `decide +kernel` checks of Go's case tables move to eight modules** (`OrbitCheck0`-`7`, grouped by measured time, 27-30s each) that Lake builds in parallel. The chain through `Orbit` goes from **228s to about 30s**. Names and statements are unchanged.

### Measured: etcd-grove built against the PR (manifest pointed at `f96e1adc2`, not committed)

| | base | with #776 |
|---|---|---|
| wall | 29m38s | **29m03s** (-35s) |
| CPU | 16h13m | **16h09m** (-4m) |
| longest import chain (the bound with unlimited cores) | 16m19s | **13m24s** (-2m55s) |
| critical path: compiling / idle | 14m27s / 15m11s | 11m35s / 17m28s |
| modules | 42513 | 42522 (the 9 new Orbit modules) |

At 40 jobs the wall time barely moves. Nearly all 40 slots are busy for most of the build (28 compiles on average): the build is limited by throughput, and its tail is our crash `NewServer*` proofs (`NewServerFreshCore` 2m01s, `NewServerRestartGuardedLinked` 2m21s). Those are under active development, so I left them alone. The shorter chain pays off only with more jobs, or once that tail is shorter. Perennial's `etc/lean-ci.sh` passes on the branch (3882 modules).

### Tried and dropped

- One module per `Orbit` check (28 modules, 0.6-13s each). The chain was 13s instead of 30s, but there were 20 more modules to maintain. Grouping by time keeps the chain well under the critical path.

### What is left

- `internal.strconv.initialize` still takes 62s, not profiled. It is no longer on the critical path.
- The critical path is now ours. After Perennial's prefix (about 8 minutes, through `math.big`), the chain runs through mvcc and `etcdserver.apply.DispatchKVL` to the crash `NewServer*` tail. That tail is the lever once those files settle (12-25's proposal: split the walk into lemmas that are elaborated in parallel).

## Build performance (2026-12-26, branch `perf/2026-12-26`)

Target: Perennial's `internal.strconv.initialize`. On 12-25 it took 9m11s and was the longest step on the critical path. The VM stays nearly idle in minutes 8-12 waiting for it, and 28146 of our modules import it through `fmt`. The fix is in Perennial's tactic, not its translator: mit-pdos/perennial#774 (draft, branch `perf-strconv-init`, `720c64a1f`). Nothing in this repository changes. The gain arrives with the pin bump that brings #774.

### The cause, and the change

`wp_auto` steps through a run of `let:`s of values with an environment and substitutes it into the body once (`iWpLetRun?`). Looking a variable up walked the environment binding by binding and proved a name disequality (`strNeProof`) for every newer binding. A body that uses all n variables of its run therefore needs n²/2 disequalities. `pow10Tab`'s run has 1392 `let:`s, which is about a million disequalities: the 599 MB `.olean.private`.

In #774, a run of at least 64 `let:`s with increasing names (goose's `$v0`, `$v1`, ...) is written as `envRun P envNil`, which is definitionally the same environment. Its variables are looked up by position (`envRun_lookup`), from one kernel-checked proof per run that the names are distinct (`runNamesDesc`, as unicode's `namesSorted`). Nothing trusted changes: `Golang/Theory/{ProofMode,SubstEnv}.lean` and the docs.

### Measured (VM, artifact cache off)

| | before | after |
|---|---|---|
| `internal.strconv.initialize`, alone on a quiet VM: wall | 430s | 247s |
| peak memory | 12.8 GB | 2.8 GB |
| proof (`.olean.private`) | 599 MB | 37 MB |
| Perennial's `etc/lean-ci.sh`, 3871 modules, rebuilt from `ProofMode` down, -j40: wall | 546s | 312s |
| `internal.strconv.initialize` in that run | 535s | 239s |
| `unicode.Orbit` | 259s | 204s |
| `strconv.initialize` | 44s | 16s |
| sum of module times | 3695s | 3284s |

**Projected for our build** (12-25's numbers): the longest chain falls from 1328s to 1069s. With `initialize` at about 250s, the chain through it (about 1030s) is no longer the longest, so about 4.3 minutes come off the wall time. The new longest chain runs through `unicode.Orbit`, whose share of the saving was not simulated. CPU falls by about 6.5 minutes per build: `initialize` -300s, `Orbit` -55s, `strconv.initialize` -28s.

### What is left, and what was tried

- Of the 247s, `wp_auto` takes 222s on `pow10Tab`'s array literal of 696 `uint128` struct literals: 8558 pure steps through `go.composite_literal_array`'s `ArraySet` chain. `gooseExprSimp` over the remaining literal takes 125s and taking the steps 92s, both quadratic. This needs a Perennial follow-up: an `arrayLitPureWp?` for arrays of composite literals, as unicode's `wp_array_lit_lits` does by hand.
- Kernel `rfl` for the lookups (no proof term per comparison): measured locally, the kernel decides `String` equality through UTF-8 at 0.26 ms per comparison (45k comparisons in 11.6s), about 250s for this run. Dropped.
- No proof file of this repository changed. No etcd-grove build was run: the branch changes only this file.

## Build performance (2026-12-25, branch `perf/2026-12-25`)

The branch is off lean `c147d1be98b`. Base: a cold `etc/timed-build.py` on the VM (40 jobs, artifact cache off, a fresh sync dir), VM load 1-150: **38m13s wall, 19h12m CPU**, 42472 modules. Critical path 20m44s of compiles and 17m29s idle, bound 22m33s. Nothing landed: no proof change was measured faster. This run looked for levers other than `abstractBullets`; what it found is for Perennial.

### Where the wall time goes

Compiles running, averaged over two-minute windows: about 38 of 40 from minute 2 to 8, then **12.5 and 1.5 in minutes 8-12**, then 30-38 until minute 26, and **7, 2, 2, 0 in minutes 32-40**. There are two gaps:

- **Minutes 8-12:** the build waits for Perennial's `internal.strconv.initialize` (3:14 -> 12:25, 9m11s). 28146 of this repository's 38163 modules import it transitively, through Perennial's `strconv.Link` -> `fmt.Link` (285 of our modules import `fmt.Link` directly) and `encoding.binary`, `reflect`, `math.big`. Our imports cannot avoid it. The fix belongs in Perennial (Proposals, below). Upper bound: with `initialize` at 0s, the simulated longest chain falls from 1328s to 1069s (12-24's times; the next step is Perennial's `unicode.Orbit`). About 3.5-4 minutes of wall time are idle cores while `initialize` compiles.
- **Minutes 32-38:** the crash `NewServer*` tail (`NewServerFreshCore` 2m03s, `WriterIncomingWalkCoreLinked` 1m01s, `NewServerRestartGuardedLinked` 2m49s). Not touched: those files were changed on the start-up branches (`p2-su-*`) in the last two days.

### Where the CPU goes

- **The per-module floor.** 36269 of the 42472 modules compile in under 2s, and together they take 7.34h of the 19.2h. The floor is the import: 0.31-0.50s per module (`-Dprofiler`). An empty file that imports only `Perennial.Proof.ProofPrelude` already takes 0.38s of user+sys. A Spec module takes 0.50s, so this repository's own imports add about 0.1s. About 4.4h of the build is loading Perennial's prelude. That is a Perennial/Lean question (what the prelude's import rebuilds per module), not ours.
- **Proof terms.** The `.olean.private` files total 49 GB (12-24's build; 293 modules over 20 MB hold 11.8 GB). Writing them is profiled as `.olean serialization`: 18s of `InternalRaftRequest.PbModelAppend`'s 194s (133 MB) and 85s of `strconv.initialize`'s 592s (599 MB). It is proportional to the size of the proof terms, and nothing in a proof file changes it cheaply.
- **The slowest idle module of ours,** `InternalRaftRequest.PbModelAppend` (296s CPU): a trace at 300ms shows no hot tactic. Its three 1750-line theorems (`wp_proof`, `wp_proofRo`, `wp_proofErr`) each take 38-57s, spread over 32 fields of about 0.8s each. The rest is the kernel (43s), simp (16s) and serialization. Without `abstractBullets` the module is 3.5% slower (194 -> 201s user) and its proof terms 19% larger (144 -> 172 MB), so the option stays. `wp_proof` (owned) cannot be derived from `wp_proofRo` (read-only, persistent), and `wp_proofRo` could be derived from `wp_proofErr` only by changing its hypotheses and regenerating `Link`, so they were left alone.

### Tried and dropped

- `abstractBullets 20` on 23 raft modules (main tree, idle; their copies in `RaftTla/`, `RaftNoAx/`, `KvRaft/`, `RaftWitness/` would multiply a gain by 4-5): proof modules `stepLeader/Rest`, `RawNode__StepAbs`, `raft__Step/MsgRest`, `newRaft`, ..., and defs `InvRaftPhys`, `Protocol/Refinement`, `InvApi`, `InvRawnode`, .... One pair each: -3.4% to +16%. Only `InvRawnodeReady` reached -5% (12.7 -> 12.0s), and the others were within ±3%. Nothing kept. This confirms 12-24's finding that the option is used up.

### Proposals

- **Perennial, `internal.strconv.initialize`** (9m11s, the critical path's longest step). The translation of `pow10Tab`'s initializer (`Perennial/Code/internal/strconv.lean`, `initialize'`) binds the table's 1392 `uint64` constants with 1392 nested `Let "$vN" (Val #(W64 ...))` around one `CompositeLiteral (ArrayType 696 uint128)`, and `wp_auto` steps through them one at a time. Each step substitutes into the whole remaining literal, so both the work and the proof term are quadratic. Profile (VM, `-Dprofiler`): 592s user. One `wp_auto` takes 279s. The proof term is a 599 MB `.olean.private`: pre-definitions 77s, sharing 35s, kernel 72s, serialization 85s. There are two possible fixes, both general and in Perennial: (a) Goose emits a literal's constant elements in place, with no `Let` per element; (b) a WP lemma that discharges a run of `Let x (Val v)` in one step. Expected gain: about 3.5 minutes of wall time on the VM, and 9 minutes of CPU, in every build that imports `fmt`. `unicode.Orbit` (4m47s) is the next slowest Perennial module; it was not examined. To be filed in `notes/perennial-changes.md` by a non-perf branch (`check.py` keeps perf branches to proofs and STATUS).
- **Perennial/Lean, the import floor:** about 0.38s of `ProofPrelude` per module, times about 42k modules, is about 4.4h, 23% of the build's CPU. Profiling what the import rebuilds (instance and simp discrimination trees, environment extensions) is the next step. It has to be done in Perennial.
- **Ours, when the start-up branches have landed:** the crash `NewServer*` tail (about 6 minutes of a near-idle VM at the end of the build). Split the walk into separately stated lemmas, so that Lean elaborates them in parallel. Wall time only.

## Build performance (2026-12-24, branch `perf/2026-12-24`)

The branch is off lean `039db41bfe4`. Base: a cold `etc/timed-build.py` on the VM (40 jobs, artifact cache off, a fresh sync dir), VM load 80-220: 43m03s wall, 21h43m CPU, 41406 modules. Critical path 20m46s of compiles and 22m17s idle, bound 23m01s; Perennial's `strconv.initialize` 8m34s, then the bbolt `Read`/`Api` chain and the crash `NewServer*` tail (`NewServerFreshCore` 2m03s, `NewServerRestartGuardedLinked` 2m56s).

### The change: `set_option abstractBullets 20` in 16 more proofs

As 2026-12-21..23's. Measured: the 158 proof modules of 7s CPU or more in the base build that none of those sweeps measured (new since, or then busy on a branch), not generated, not linking, not `NewServer*`, under 20 GB, and idle (no change on lean or an origin branch in the last two days); each as built and with the option, one Lean process at a time (`lean -j4`, the module's `.setup.json`, user+sys, `ulimit -v` 64 GB). The 39 at -5% or better ran twice more; kept the 16 faster in all three pairs by -3% or more on average: summed means 142.3 -> 127.5s (**-14.8s, -10.4%**). Largest: `watchGRPCStream.serveSubstream` 22.0 -> 18.9s, mvccfull `stream.receive` 25.0 -> 22.3s, KvRaft `getMsg` 8.8 -> 6.9s, EpaxosStar `LbFlag` 9.7 -> 8.8s. RaftTla's copy of `SnapshotMetadata.PbModelDecodeField` regenerated.

- **Cold branch build:** passed, but at VM load 100-360: the untouched modules took 28.33h against 21.67h (ratio 1.31), so its totals (1h00m wall, 28h23m CPU) do not compare with the base. The edited modules, corrected by that ratio, 170.8 -> 177.7s: `serveSubstream` ran at the load peak (20.4 -> 54.2s raw). Rerun against the built branch, three pairs each at load 140-240: `serveSubstream` -4.2%, `stream.receive` -9.5%, `LbFlag` -13.0%, `getMsg` -10.4%.
- **Fingerprint:** identical (322 axioms, 145952 definitions, 9615 roots). `etc/tcb-report.py --check` and every collection pass; `check.py` 0 FAIL (one WARN: the regenerated RaftTla copy).

### Tried and dropped

- The other 23 of the 39: not faster in every pair (`storeTxnCommon.rangeKeys` -4.4% on average but slower once, `EtcdServer.PromoteMember` +2.5%, `MemberAddResponse.PbModelDecodeField` +8.6%, ...). The 119 others were under -5% in the first pair.

### Proposals

- The sweep has now covered every idle proof module of 7s or more. What is left of this lever is modules under 7s (a few tenths of a second each) and modules busy today. The critical path's levers are unchanged: Perennial's `strconv.initialize` (a Perennial proposal), and restructuring the crash `NewServer*` proofs (where the option makes things slower).

## Build performance (2026-12-23, branch `perf/2026-12-23`)

The branch is off lean `71f42a675e0`. Base: a cold `etc/timed-build.py` on the VM (40 jobs, artifact cache off, a fresh sync dir), VM load 35-130: 40m57s wall, 19h04m CPU, 40063 modules. Critical path 21m38s of compiles and 19m19s idle, bound 23m55s; Perennial's `strconv.initialize` 8m45s, then the bbolt `Read`/`Api` chain and the crash `NewServer*` tail.

### The change: `set_option abstractBullets 20` in 84 more proofs

As 2026-12-21's and 12-22's. Measured: the 554 proof modules of 7-27s CPU in the base build not swept before, not generated, not linking, and idle (no change on an origin branch active since 12-21; on lean in two days only the landed `wpnames` rename), outside k8s storage, grpc, `encoding/json`, `reflect` and `proto`; each as built and with the option, side by side (`lean -j4`, the module's `.setup.json`, user+sys). The 111 at -5% or better ran twice more; kept the 84 faster in all three pairs by -3% or more on average: summed means 808.2 -> 749.5s (**-58.7s, -7.3%**). Largest: `EtcdServer.snapshot` -16%, `backend.catchUpDefrag` -14%, Hraft `check/State__Replied` -13%, `antithesis/check/State__Boot` -12%, `etcdapi/server__serve` -12%. The RaftTla, RaftNoAx and KvRaft copies regenerated.

- **Cold branch build:** passed, but ran while the VM was overloaded (load 80-175, and for a while a runaway sweep process of this run, below): the untouched modules took 34.9h against 18.8h (ratio 1.86), so its wall and CPU totals do not compare with the base; the edited modules, corrected by that ratio, 1151 -> 971s.
- **Fingerprint:** identical (153668 lines).
- **Incident:** the sweep also ran `dist/crash/skel/NewServerFreshHandover` with the option, which grew to 568 GB and stalled the shared VM. Later sweeps must skip the crash `NewServer*` chain, run one Lean process at a time under `ulimit -v` (64 GB), and only modules that compiled under 20 GB in the base build.

### Tried and dropped

- `linter.unusedVariables` off: a profile of 40 sampled modules (all sizes) spends at most 2% in linting; not worth an option.
- Craq's `fld_step` + `wp_join`: `rpcDec_t28` is 24s of `CodecProof`'s 85s and `t28V` about 18s of `CodecSrvProof`'s; joining needs a `(Q := ...)` join with the early `return`s and a per-decoder continuation of the pure decoder (`decMetaV` carries values), about 40s of CPU for a rewrite of two macros: left as a proposal.
- `TracedHooksGlobal` fails with the option.

## Build performance (2026-12-22, branch `perf/2026-12-22`)

The branch is off lean `b8f33fe41a0`. Both builds were cold `etc/timed-build.py` runs on the VM (192 cores, 40 jobs, artifact cache off: the base in a fresh sync dir, the branch after `lake clean` of the root and the four packages), 39778 modules each, the VM otherwise quiet (load 1-3 before each).

- **Base:** 31m27s wall, 15h12m CPU. Critical path: 17m02s of compiles and 14m26s idle; lower bound 19m04s, through Perennial's `strconv.initialize` (7m19s). The chain ends in `dist/crash/skel/NewServerFreshCore` (2m01s) and `m1/NewServerRestartGuardedLinked` (2m20s).
- **Branch:** 31m22s wall, 15h10m CPU. The untouched modules took 14.994h and 14.985h (ratio 0.9994), so the builds compare directly.
- **Edited modules** (30: 27 and three generated copies of `node__run_gated`): 782.0 -> 690.7s CPU (**-91s, -11.7%**), every one faster. `EtcdServer.applyEntryNormal` 214.9 -> 173.5s CPU, 147 -> 103s wall (it is multi-threaded); `uberApplier.dispatch` 44.8 -> 39.5s; `node__run_gated` 18.1 -> 15.9s in each of its four trees. None is on the critical path.
- **Fingerprint:** identical, 152377 lines (roots built first).

### The change: `set_option abstractBullets 20` in 27 more proofs

As 2026-12-21's 43 (that section). Measured: the 114 slowest proof modules of the base build (CPU >= 15s) that 12-21 did not sweep, not generated, not changed in the last two days on lean (but by 12-21's perf commit) or on the 40 origin branches active since 12-20; each as built and with the import and option, side by side on the VM (`lean -j4`, the module's `.setup.json`, user+sys). The 29 at -5% or better ran twice more; kept the 27 faster in all three pairs by -3% or more on average: summed means 613.1 -> 549.1s (-10.4%).
- Examples: `EtcdServer.applyEntryNormal` 173 -> 141s (-18.6%), `node.run_gated` -12.5%, `watchableStore.syncWatchers` -10.9%, SwiftPaxos `TableFastAck` -10.5%, `streamWriter.run` -10.1%, Hraft `Raft.runCandidate` -9.0%, `uberApplier.dispatch` -8.9%.
- **The `NewServer*` family** (`NewServer`, `NewServerLent`, `NewServerR`, `NewServerFreshCore`, `NewServerRestartCore{,Sel,SelRt}`, 100-130s each) is slower with the option: +3 to +10% at N = 20, -2 to +8% at N = 60, -2 to +4% at N = 150. Their bullets restate large goals (12-21's finding), so it stays off.
- **Other N:** N = 10 and N = 40 on 12-21's 43 modules were -3% to +6% against N = 20, noise; they stay at 20.

### Proposals

- The remaining leads stand: the critical path's tail is the crash `NewServer*` chain (`NewServerFreshCore`, `NewServerRestartGuardedLinked`), where the option does not help; a proof restructuring there (smaller goals per step) is the next wall-time lever. Craq's `fld_step` + `wp_join` (the same macro is in the other parts' rpc codec proofs), `linter.unusedVariables` off package-wide, and `strconv.initialize` to Perennial (7m19s, the chain's longest step).

## Build performance (2026-12-21, branch `perf/2026-12-21`)

The branch is off lean `205dc533556`. Both builds were cold `etc/timed-build.py` runs on the VM (192 cores, 40 jobs, artifact cache off: the base in a fresh sync dir, the branch after `lake clean` of the root and the four packages), 39360 modules each.

- **Base** (VM load 2 at the start): 33m51s wall, 16h06m CPU. Critical path: 18m28s of compiles and 15m23s idle; lower bound 20m06s, through Perennial's `strconv.initialize` (8m36s).
- **Branch:** 48m07s wall, 22h01m CPU, but at VM load 100-430 from other users: the modules the branch does not touch took 36.9% more CPU, so the totals do not compare.
- **Edited modules** (44, with RaftTla's regenerated `PbMsgDecCore`): 1996.5s -> 2655.1s raw. Corrected for load by the untouched modules that ran at the same time (each edited module's CPU divided by their branch/base ratio), the result is 1818.4s, **-178s (-8.9%)**, which matches the paired runs.
- **Fingerprint:** identical, 151173 lines (roots built first).

### The change: `set_option abstractBullets 20` in 43 proofs

`Proof/AbstractBullets.lean` (2026-10-26, written for `etc/lean-check.py --split`) proves each `·` block of at least N lines as an auxiliary theorem (`mkAuxTheorem`), which is instantiated and kernel-checked when the block ends. Before this run, no module of the build imported it. For one long theorem, that cuts the work done once its proof is complete: `WAL__ReadAll` (one 2570-line theorem, 89s profiled) spent 26.5s in `instantiate metavars` (3.4s), `share common exprs` (5.6s), `process pre-definitions` (5.9s) and the kernel (11.6s), and its tactics were spread thin (one tactic over 0.2s).

- **Measured.** I ran 175 of the slowest idle proof modules (12-21 base build, not on a branch active since 12-19, not generated) as built and with the import and option, side by side on the VM. Each pair used `lean -j4` with the module's `.setup.json` (the five plugins, plus `Proof.AbstractBullets`'s artifacts), timing user+sys. The 45 that were -5% or better were run twice more. I kept the 43 that were faster in all three pairs and at least 3% faster on average: summed means 3075 -> 2806s (VM load 2-430 during the runs).
  - Examples: `raft/antithesis/check/State__OnDisk` 99 -> 83s (-17.5%), Hraft `check/State__Reply` -16.9%, KvRaft `Replica__run` -15.8%, `os/RemoveAllRec` -14.1%, `tracecheck/NewTraceWith` -13.1%, `watchGRPCStream.run` -12.0%, `WAL__ReadAll` 152 -> 134s (-11.8%), `InternalRaftRequest.PbModelDecodeField` 228 -> 214s (-6.3%).
- **Where it loses.** Modules made of many small theorems, or whose bullets restate a large goal (each auxiliary statement repeats the goal, so its kernel check costs more), got slower and are left alone. Examples: `raftNode.start` +12%, `bootstrapBackend` +10%, `PureLc/Vals` +9%, `BootstrapBackendVse*` +5-7%; 12-17 had the same result for `NewServerR` and `NewServerFresh*`. Hraft's `NewRaft` does not elaborate with the option.
- **Trust:** each module adds one import of `Proof.AbstractBullets` (Lean meta code, untrusted; in a module's `Proof/` tier, which tier-check accepts) and one option. The kernel checks every auxiliary theorem as it would have checked the proof the theorem replaces. Nothing that is stated changes. `check.py` reports 0 FAIL, and one WARN for the regenerated RaftTla copy.

### Proposals

- **More modules, by measurement.** The sweep covered the 175 slowest idle modules at N = 20. Busy modules (the `NewServer*` chain, `applyEntryNormal`, the crash `m1/restart/skel` proofs) and other values of N (10, 40) are not measured. 12-17 measured `NewServerR` at N = 60 (kernel 34 -> 29s, within noise on the wall) and NSFG blew up in memory, so each module needs its own pair.
- The earlier proposals stand: Craq's `fld_step` joined by `wp_join` (about 30s), `linter.unusedVariables` off package-wide, and `strconv.initialize` to Perennial (8m36s in this base, the chain's longest step).

## Build performance (2026-12-20, branch `perf/2026-12-20`)

The branch is off lean `fac2d8ac2f5`. Both builds ran on the VM (192 cores, 136.71.152.30), quiet (load 1-4). Each was a cold `etc/timed-build.py` (40 jobs, artifact cache off: the base in a fresh sync dir, the branch after `lake clean`), 39149 modules each.

- **Base:** 29m54s wall, 15h01m CPU. Critical path: 15m55s of compiles and 13m59s idle; lower bound 17m22s.
- **Branch:** 29m52s wall, 14h56m CPU.
- **Comparability:** the untouched modules took 14.986h in the base and 14.910h in the branch (-0.5%, noise).
- **Edited module:** Vr's `vsrnetjson/PayloadDec.lean` 128.2s -> 79.1s CPU. Not on the critical path.
- **Fingerprint:** identical, 150771 lines.

### The change (paired: base and new side by side on the VM, `lean -j4` with the build's five plugins, user CPU, three runs each)

PayloadDec: 94.6s -> 58.9s user, 41.7s -> 26.8s wall. Its kernel time was 31s and its `word` calls 19s (172 calls).
- **Index equations by rewrite and `omega`.** The goals `uint.nat (W64 ((n : Nat) : Int)) = ...` (each member's `hvz`/`hez` and the loop invariant's index) took `word` 200-400ms each, also with `clear_props_except`. They now rewrite by a local lemma `vsrnet.uint_nat_W64_natLt` (`n < 2 ^ 64`) and close by `omega`, side goal included: 107 calls, `word` 19.0s -> 1.3s, `omega` 2.0s -> 3.5s. The `iexists 0` invariants (`uint.nat (i + W64 1)`) keep `word`: no `W64` of a natural to rewrite.
- **Member names decided once.** `Member.spec_plain`'s premise `∀ c ∈ go!"name", JsonScan.okB c` was `by decide` at each of its 39 uses, about 0.1s of tactic and 0.075s of kernel each. Eleven lemmas `vsrnet.okB_key_<name>` decide it once per name.

### Findings

- **Per-module start-up is import loading, not the plugins.** On the VM (user+sys, five runs each): `lean` on an empty file 0.09s with or without the five `--plugin`s (no measurable dlopen/initialization cost); `Spec/strings/Join.lean`'s imports alone 0.34-0.35s; the whole file 0.37-0.40s. So the 25k small modules' ~4h of CPU is loading their import closures (half of it system time: mapping the `.olean`s); only smaller closures (a Spec file importing less) cut it.
- **Profiled and left (no single cheap pattern):**
  - Craq's `wp_rpcDec_t28` (18.7s, in `CodecProof`) and `wp_rpcDec_t28V` (17.9s, in `CodecSrvProof`), each with 2.6s of kernel: the `fld_step` macro continues both branches of every optional field, so a five-field struct runs the rest of the decoder 32 times. Joining the two branches after each field (`wp_join`, as `etc/hraft-codec.py`'s proofs do) would make it linear, a restructuring of the macro and of the pure decoder's use in `struct_close`.
  - Gryff `PureLc/Vals`: `stepPreAccept_v` 19.8s and `stepPrepareReply_v` 17.4s, about 70 leaves of `vk_fin` at 0.2-0.27s each, spread over its automation.
  - Vr `PayloadEnc`'s `wp_jencAny_payload` (21.3s, 3.3s kernel): each of its eleven cases runs `wp_auto` through `jencAny`'s type switch (1.0-1.7s each, growing with the case's position).
  - Gryff `Wire/Proof/Gryff1`, `Gryff2`: `PreAcceptReply`'s `Marshal`/`Unmarshal` 8.3s and 7.3s, the rest 2-4.7s each.

## Build performance (2026-12-19, branch `perf/2026-12-19`)

The branch is off lean `91c3d36fee2`. Both builds ran on the VM (192 cores, 136.71.152.30), which was quiet (load 1–3 from other users). Each was a cold `etc/timed-build.py` (`lake clean`, 40 jobs, artifact cache off).

- **Base:** 29m54s wall, 14h58m CPU. The chain's lower bound is 17m23s; the critical path is 15m54s of compiles plus 14m00s of idle time.
- **Branch:** 29m50s wall, 14h56m CPU.
- **Comparability:** the modules the branch does not touch took 14.818h of CPU in the base and 14.817h in the branch, so the two builds compare directly.
- **Edited modules:** 557.0s -> 454.2s CPU (−103s, −18%). None is on the critical path.
- **Fingerprint:** identical, 152163 lines.

### Where the time goes

- **The critical path is mostly idle time.** The wall time is about the total CPU divided by Lake's 40-job pool: 14h58m / 40 ≈ 22.5 min of compiling, against 29m54s of wall time. A CPU second saved anywhere is worth about 1/40 s of wall time. The idle steps on the chain (bbolt's `Read.*`, 20–50s each) are Lake waiting for a free slot.
- **Small modules:** 25k modules under 1s of CPU each make up 3.8h. Spec files of 30–100 lines take a median of 0.44s, which is per-process start-up and import loading.
- **`word` and `omega` in the 337 slowest non-busy proofs:** they took 638s and 210s of 7935s user CPU (11%). Of that, 40s was `word` calls that failed inside `first` alternatives.

### The changes (paired: base and new side by side on the VM, `lean -j4` with the build's five plugins, user CPU)

- **`word` fails fast when deciding whether a list is empty (52 proofs).** The MergeFrom and Append proofs (etcdserverpb, membershippb, QuePaxa's codecs) tried `have : X.length ≠ 0 := by word`, then `= 0`. A failing `word` costs about three times a successful one (155ms against 53ms). Each alternative now first takes the branch's `if` fact (`‹sint.Z (W64 0) < sint.Z (W64 ↑X.length)›`), so the wrong one fails at once.
  - Total: 244.6s -> 171.8s.
  - SnapshotResponse.MergeFrom 15.6 -> 10.0s, Member.MergeFrom 14.8 -> 9.2s.
  - AuthUserChangePasswordRequest and InternalAuthenticateRequest, `.MergeFrom` and `.Append`: about −4.5s each.
  - Seven more files with the pattern were left as they were: three failed to compile with the edit, and four measured no faster.
- **Lease.PbModelSize: 26.5s -> 9.3s.** It split on the three fields being zero in all 16 branches, and ran `word` on all 256 combinations. The combinations the branch's own `if` facts exclude are now closed by the contradicting hypothesis first.
- **raft's decoders (`PbMsgDecCore` 39.8 -> 37.5s, ConfState.PbModelDecodeField 30.7 -> 30.4s, each compiled twice).** Each `hnk` case tried `exact ‹¬num = W64 k› (by word)` for every `k` in turn. Each alternative now checks `guard_hyp h1 : N = k` first. Ten smaller decoders with the same pattern measured no faster and were left alone.
- **InternalRaftRequest.PbModelDecodeField: 107.1s -> 101.6s.** Its 35 skip branches' `word` calls now run after `clear_props_except` with the two to four facts each needs.

### Tried and dropped

- **IRR.PbModelDecodeField (131s, one 7000-line theorem):** profiled per tactic line with the plugins. Tactics take 65s, of which `wp_if_destruct` is 13s and `wp_auto` 14s, growing with the size of the remaining code. The kernel takes 11.6s. `word` is 12s, and only the `clear_props_except` change above paid. Nothing else is concentrated.
- **QuePaxa `ProposerMessage_Proposal.PbModelAppend`:** I replaced the `exfalso; word` attempt with a fixed goal choice. It failed to compile, because the contradictory goal is not always in the same position.

### Finding

The default `lake build` (`etc/timed-build.py`) leaves `fingerprint.py`'s root modules not up to date: `--no-build` lists `WAL__CloseU`, `CloseLaw`, `HandleAlloc`, raft's `node__*` and others. A `lake build <roots>` right after the build rebuilt 122 modules in 79s. Those modules had been compiled in the build itself, so something in their trace differs between a library-target build and a module-target build. Until that is found, a perf run must build the roots (`proof_roots.root_modules()`) before `fingerprint.py`.

## Build performance (2026-12-18, branch `perf/2026-12-18`)

Off lean `43bd1ef0e80`, on the VM (192 cores, 136.71.152.30). Cold `etc/timed-build.py` (`lake clean`, 40 jobs, artifact
cache off) of the base: **37m42s wall, 18h28m CPU**, chain lower bound 19m47s, but at VM load up to ~420 mid-build (other
users), so its compiles ran slow (newBackend 167s CPU against 80s on 12-16).

- **Profiling outside Lake must load the build's native plugins.** Lake runs every module of this package with
  `--plugin` for Iris's, Batteries', Qq's and Perennial's `PerennialMeta` shared libraries (the module's `.setup.json`), so
  their tactics run natively. A plain `lake env lean FILE` (how the earlier runs profiled and paired) runs them in Lean's
  IR interpreter instead. It reports "interpretation" (mostly `Iris.ProofMode.frameSep`) at 15–25% of a raft proof's CPU,
  and it takes up to 2.4x the build's time: `PbMsgDecCore` 99s plain against 41s with the plugins, and
  `ConfState__PbModelDecodeField` 77s against 31s. It also fails on `set_option linter.unreachableTactic` (Batteries'
  option): that is 12-16's "Unknown option". So the per-call `word`/`omega` timings of 12-17 were taken interpreted; the
  modules did get faster, but by less in the build than the paired numbers say. The scratch tools
  (`/home/ubuntu/.claude-B/jobs/ca522f3a/tmp/perf1218/tools/prof2.sh`, `pair.sh`) now pass the five `--plugin`s.
- **One change: the unused-variables linter off in 171 proofs.** With the plugins loaded, the 400 slowest non-busy proof
  modules spend 2.7% of their CPU linting (266s of 9763s), almost all of it `linter.unusedVariables` walking the finished
  proof (HandlePreAcceptReply 6.84s with it, 0.23s without it; InternalRaftRequest__PbModelSize 6.03s against 0.84s). Each
  module whose linting took at least 0.5s sets `set_option linter.unusedVariables false` after its `@[expose] public
  section`, as 1394 proof files already did. The raft files' copies were regenerated (`gen-raft-tla.py`, `copy-part.py`).
  Paired (base and new side by side, `lean -j4` with the plugins), the user CPU of 164 of them went from 4604s to 4451s
  (−153s, −3.3%), and raft's copies save about 35s more. HandlePreAcceptReply 42.1 -> 35.0s, IRR `PbModelAppend` 123.8 ->
  119.4s, `PbModelSize` 92.4 -> 88.5s, FastAck 54.8 -> 51.0s, `RawNode__StepAbs` 37.5 -> 34.0s. None is on the critical
  path.
- Cold build of the branch (before merging lean): 30m12s wall, 15h07m CPU, chain >= 17m38s. The modules it does not touch
  took 16.7% less CPU than in the base build (VM load), so the totals do not compare. The edited modules (with their
  copies) went from 8172s to 5868s (6805s scaled by the others' ratio). Fingerprint identical (150422 lines).
- **Raft is compiled four times.** Its proofs are 14% of the build's CPU (main 2592s, RaftTla 2463s, RaftNoAx 2105s,
  KvRaft 2083s in the base): the parts' files are generated copies, so a speedup in a main-tree raft proof counts four
  times. Profiled with the plugins, raft's slowest proofs (`RawNode__StepAbs` 35s, `stepLeader/Rest` 26s, `PbMsgDecCore`
  41s, `ConfState__PbModelDecodeField` 31s, `newRaft`, `MsgRest`) have no step over 0.1s besides one kernel check of 3–4s
  each. Their time is spread over hundreds of small tactic calls (`word` ~45ms each), so only the linter was worth
  taking.
- Re-measured: `Perennial.Proof.internal.strconv.initialize` is still the chain's biggest step: 7m23s on it (441s CPU,
  12.9 GiB), from 2:28 to 9:51 (12-17's Perennial proposal stands).

Proposal (outside the skill's rules; not done): `linter.unusedVariables=false` for the whole package (`weakLeanArgs` or
`leanOptions` in the lakefile) would take the rest of that 2.7% everywhere, with no per-file lines. Separately, the
critical path sat idle for 19m27s of the base's 37m42s because Lake's 40-job pool was full: under load, Lake does not
schedule the chain first.

## Build performance (2026-12-17, branch `perf/2026-12-17`)

Off lean `7093b38d460`, on the VM (192 cores again since 12-17, 136.71.152.30). Cold `etc/timed-build.py` (`lake clean`,
40 jobs, artifact cache off) of the base: **34m58s wall, 17h41m CPU**; chain lower bound 19m53s.

- **The chain's longest step is Perennial's**: `Perennial.Proof.internal.strconv.initialize` took **9m23s** (563s CPU,
  12.3 GiB), from 2:30 to 11:53, new with Perennial `8cc0b761` (pinP2). Profiled alone (`fvAnnot=false`): 400s, one
  `wp_auto_lc` over strconv's constant tables 198s, pre-definitions 51s, kernel 41s. Not ours to edit; a Perennial
  proposal: prove the tables' initializers by a lemma per table instead of `wp_auto` stepping each element (or keep the
  big tables out of the stepped code), at least `fvAnnot=false` for that module (Perennial keeps the default here).
- **One change: `word`/`omega` over only the facts they need**, in 11 proofs. Every `word`/`omega` call of 60 slow
  modules outside the busy areas was timed (a scratch copy with a timing wrapper around each call); the slow ones
  (0.5–9s a call) ran in contexts of 50–150 hypotheses, where the goal needed two or three. They now run after
  `clear_props_except [...]` or as `omega_only [...]` (`OmegaOnly.lean`). Paired (`lean -j4`, base and new side by
  side), user CPU: RunLoop 51 -> 25s, ConnectToPeers 31 -> 17s, ConsensusObj.Marshal 55 -> 41s, RecSyncProof 86 ->
  72s, modelReadMIMEHeader 70 -> 60s, newChains 31 -> 21s, Strongconnect 38 -> 30s, installSnapshot 30 -> 26s,
  computeFirstUnk 26 -> 22s, Propose 38 -> 35s, appendEntries 41 -> 38s: 497 -> 387s in all (-22%).
- Cold build of the branch (before the merge of lean): 31m16s wall, 15h32m CPU, chain >= 18m20s; but the modules it
  does not touch took 11.8% less CPU than in the base build (VM load), so the totals do not compare. The 11 modules:
  694 -> 416s CPU there. None is on the critical path. Fingerprint identical (150292 lines).

Findings, not changed: the `word` calls left are spread (PayloadDec: 300 calls of ~0.08s); the per-module start-up
(modules under 5s) remains most of the CPU; PorcupineDag `addToFrontier`'s `word` calls are slow (1–2s) even in
small lemma contexts, so there the cost is `word`'s own fallback steps, not the context.

## Build performance (2026-12-16, branch `perf3/2026-12-16`): what is left on the critical path

Off lean `e9a1fb84c97` (after perf2's import trims), on the 192-core VM. Measurements only: no proof change measured faster,
so nothing but this section landed. Raw data, scripts and logs: `/shared/tmp/ps2/perf3/` (`HANDOFF.md`).

- Cold `etc/timed-build.py` of the base (mean load 184): **16m52s wall, 24h26m CPU**; critical path 12m45s of compiles plus
  4m08s idle, at least 13m00s with unlimited cores (12.36 min weighing each module min(wall, CPU)). The chain ends
  `apply.DispatchKVL` (41s) -> `NewServerR` (2m29s) -> 37 short steps -> `NewServerFreshGuardedLinked` (2m12s) -> `Results`.
  `applyEntryNormal` is no longer on it.
- **The tail is flat.** Setting one module's time to 0 shortens the chain by: NSFG 32s, `DispatchKVL` 11.7s, `NewServerR`
  4.6s, every other module 0s (`NewServerRestartGuardedLinked` 2m13s, `NewServer` 2m07s, `NewServerFreshCore` 2m04s,
  `applyEntryNormal` 2m17s, rpctypes' `InitLinked` 3m01s, raft's `RawNode.StepAbs`/`Refinement`/`InvRaftPhys` all end
  within 25s of it). So perf2's proposals 2 and 3 (`Spec/` import trims on the os/bbolt/mvcc chain, mvcc `Model`'s pure
  definitions out of `cache.v3.InvEtcdTxn`) cannot shorten the build now: that chain has 2+ minutes of slack against the
  tail (zeroing mvcc `InvStore`, `BackendBridge` or `Fs.Write` gains 0s). Not done.
- **Where a monolith's time goes** (native profiles, quiet VM): `NewServerR` 144s = ~55s tactics, 34s kernel, 10s share
  common exprs, 11s process pre-definitions, 7s instantiate mvars, 15s `.olean` serialization; NSFG 154s = ~60s tactics,
  42s kernel, 16s sharing, 11s pre-definitions, 5s instantiation, 16s serialization. About 60% of each is work on the
  finished proof term, single-threaded.
- **Kernel time grows faster than the proof** (truncated copies, `sorry` after line L): NSFG kernel 1.3s at line 765,
  8.0s at 1323, 19s at 1766, 31s at 2398, 48s at 2909; `NewServerRestartGuardedLinked` 1.1s at 628, 9.4s at 1288, 26s
  at 2082, 38s at 2809. No hot spot (unlike NSFG's `Hmlock` frame, fixed before): the cost per line rises with depth.
  Splitting such a proof into two theorems would shrink the kernel's work as well as parallelize it, but its midpoint
  (the Iris context and the WP of the rest of the Goose body) cannot be stated by hand at a reasonable cost: that split
  is for the proofs' owners, by factoring the Go function's proof through intermediate specs.

Tried and dropped:
- **`asyncBullets`**: a `·` tactic that elaborates long blocks on another thread, as auxiliary theorems added with
  `Environment.addConstAsync` (the scheme Lean uses for a theorem's body; prototype kept at
  `/shared/tmp/ps2/perf3/keep/AsyncBullets.lean`). Correct, but slower: `applyEntryNormal` at N=40 lines 136s -> 169s wall,
  189s -> 250s CPU (each auxiliary statement re-states the whole goal, the Goose continuation included: ~3s of kernel
  each, serialized, and `.olean` serialization 15.8s -> 67.7s); `DispatchKVL` 37s -> 33s at N=10, 39s at N=4 (noise).
  It would also need a sign-off: `check.py` refuses `addDecl` in meta code.
- **`abstractBullets`** (the existing option, synchronous auxiliary theorems): `NewServerR` at 60 lines: kernel 34s -> 29s,
  sharing 10s -> 8s, pre-definitions 11s -> 8.6s, serialization 15s -> 19s, wall within noise; NSFG at 60 lines ran to
  147 GB of memory after 11 minutes (13.8 GiB, 2.5 min without it) and was stopped.

Proposals (not done): factor the `NewServer*` constructors' proofs (8 modules of ~2 minutes each, each one 3400-line
theorem) through intermediate specs of their Go helpers, the only lever left that moves the tail; and Lake scheduling
the critical path first under load (4 minutes idle on the chain in this build).

## Build performance (2026-12-16, branch `perf2/2026-12-16`)

Off lean `8d79f7411c8` (after the Goose chunk split), on the 192-core VM, shared (load 300-450 during the builds).
The chunk split took etcdserverpb's `chunk0` off the critical path; the question was what bounds it now.

- Cold `etc/timed-build.py` of the base: 24m26s wall, 26h03m CPU, mean load 304. Its longest import chain is 18m29s
  of compiles plus 5m58s of Lake waiting for a core: under load Lake does not favour the chain. Loaded compile times
  are 1.5-3x quiet ones (`DispatchKVL` 68.5s loaded, 44.7s quiet), so the chain is weighed with min(wall, CPU) per
  module: 15.97 min.
- The chain is **flat**: `NewServerR`, `NewServerFreshCore`, `NewServerRestartGuarded`, rpctypes' `InitLinked` and raft
  end within 30-60s of it. Setting any one module to 0s gains at most 30s (`NewServerFreshGuardedLinked` 29.6s,
  `DispatchKVL` 28.8s, mvcc `InvStore` 22.9s, `InvWatchStore` 13.5s, `BackendBridge` 11.5s).
- Two chains of equal length feed mvcc's `Api`: the backend chain (`Fs.{CommitMono,Write,Truncate}` -> `os.Crash*` ->
  bbolt `Inv.*` -> backend `InvBbolt`/`InvBackend`/`RdPool`, 5.71 min) and the mvcc chain (`cache.v3.InvEtcdTxn` ->
  mvcc `Model` -> ... -> `InvIndex`, 5.74 min). mvcc's `Model` uses only `putKv`/`zeroKv`/`empty`/`wrote` of the cache's
  `InvEtcdTxn`, plus `EtcdModel` and `u64Be`.
- The monoliths have no hot spot: `NewServerR`'s kernel time grows linearly with the proof (~1.5s per 100 lines, found by
  bisecting truncated copies), and `DispatchKVL`'s tactic time is spread (~1s a branch). `applyEntryNormal`'s two
  theorems (`wp_proofOn`, `wp_proofOnG`) already elaborate in parallel.
- Imports: with every module importing only the modules its declarations use, the chain would be 14.91 min (-64s).
  These are computed from the elaborated environments (`importAll`: the constants every declaration's type and value
  names), plus a textual over-approximation for abbrevs, notations and macros, which elaboration unfolds (the first
  try dropped `Inv.LoanDefs` from `Inv.WtxHeap`, whose `abbrev LoanX` it needs). A greedy search over single modules,
  where the importers that reached a module through a dropped import import it themselves, never editing `Spec/`.

Two commits, imports only:
- 10 modules (27 files): bbolt `Inv.WtxHeap` (-7.8s of bound), backend `InvStop` (-5.7s), etcdserver `KVChainOff`
  (-4.9s), m1 `FreshBackendSelLinked` (-3.9s), `NewServerLentDefs` (-3.8s), mvcc `RestoreRecs` (-3.4s), backend
  `CommitLemmas`, mvcc `RestoreCut`, restart `RestartToCLinked`, mvcc `RestoreVocab` (-1.5 to -2.1s each).
- `os.CrashFile` imports `Fs.Write` instead of `Fs.Specs`/`Fs.CrashTok`/`os.Base`, so it compiles beside `Fs.Specs`; its 11
  importers import the three themselves (Spec files reached them through it), est. -8s.

Measured: chain bound on the base's compile times 15.72 -> 15.11 min. Paired cold builds of base and branch, started
together (mean load 449 and 458): wall 35.0 -> 33.7 min, CPU 28.17 -> 28.14 h. Fingerprint identical (151648 lines),
`check.py` no FAIL or WARN, `tcb-report --check` and the collections pass.

Tried and dropped: greedy rounds past 10 (FsPrelude, client `ResultsOn`, ...: each -1.4s or less, and each moves
dozens of imports). `etcdserver.InvRun` without `LeaseRun` (-2.7s; 8 importers reach `LeaseRun`/`RevokeCtx` through it,
two of them Spec files).

Proposals (outside the skill's rules; not done):
- **Split the monolithic proofs** (`NewServer*`, `applyEntryNormal`, `DispatchKVL`/`DispatchAdmin`, NSFG): Lean
  elaborates the declarations of a module in parallel but never the inside of one proof. Halving the 8 longest on the
  chain into independent theorems is worth about 3 min of bound; the largest lever left, for the proofs' owners.
- **Spec files' imports**: the same trim applied to `Spec/` is worth more (`os.CrashFile`'s trim -22s if `Spec.os.CrashSt`
  imported `os.Base` itself; `Spec.mvcc.ApiState` without `BackendBridge` -15s; bbolt `Read.WCtx` -2.4s).
- **mvcc's `Model` off the cache chain**: move `putKv`/`zeroKv`/`empty`/`wrote` out of `cache.v3.InvEtcdTxn` into a
  defs module both import (definitions move: not a proof-only change). Worth little alone: the backend chain is as long.
- **Lake**: schedule the critical path first under load; at load 300-450 it waited 6-12 minutes for cores.

## Build performance (2026-12-16, branch `perf/2026-12-16`)

Off lean `32b9228f461`, on the 384-core VM (c4d-highcpu-384, spot; 192 cores until 2026-12-16 04:00Z). The question
was why a cold build uses ~60 of 384 cores. Answer: **the wall is the critical path**, not the scheduling or the cores.

- Cold `etc/timed-build.py` of the base: 18m46s wall, 22h34m CPU, average parallelism 66 (peak 378), at most one
  compile running for 19% of the wall. Its longest import chain is 18m02s (192 compiles), plus 44s of Lake's start-up
  and gaps; CPU/384 is 3m32s. On 192 cores (lean `1350f1139ef`) the same build took 22m37s, against a 20m21s chain:
  doubling the cores changed nothing.
- The chain: the translations (`Code.syscall`/`os`/`net`, grpc's `chunk0` 16-23s, **etcdserverpb's `chunk0` 1m31s**,
  client's `chunk0`), the mvcc/auth/apply proofs (`DispatchKVL` 32-52s, **`EtcdServer__applyEntryNormal` 2m33s-3m01s**),
  client `Results`, then ~45 `examples/etcd/dist/crash/m1/*Linked` modules in a ladder (8-9 minutes:
  `RestartBootstrapPre`, **`WriterIncomingWalkLinked` 64-113s**, `WriterIncomingApplyAll`, **`NewServerFreshGuardedLinked`
  3m16s-4m33s**) to `k8s.dist.crash.Results`. Every import on the ladder is used (checked on the elaborated
  environments: each module's frontier of used modules holds its predecessor).
- Each of those modules is one long theorem: CPU equals wall despite `-j4` (Lean elaborates declarations in parallel,
  not the inside of one proof). The bound recomputed with one module at 0s: `WriterIncomingWalkLinked` -113s,
  etcdserverpb `chunk0` -93s, `NewServerFreshGuardedLinked` -70s (then `NewServerRestartGuardedLinked`'s chain is
  next), `WriterIncomingApplyAll` -38s, `RestartBootstrapPre` -29s, `DispatchKVL` -24s; `applyEntryNormal` only -11s
  (`NewServerR` runs beside it).

Two commits:
- **`NewServerFreshGuardedLinked`** (the last long step of the chain): 41s of its ~85s of kernel checking was one frame,
  found by bisecting truncated copies of the proof (`all_goals sorry` at a line, kernel time from `-Dprofiler`):
  `iframe #` framing `Hmlock : memStorLock bv.storage' γs` against NodeStartSpec's premise, whose `HeapGS` instance is
  built differently (`HeapGS.mk G (atCtx X)` / `HeapGS.mk G X`). Restated in context first (`ihave #Hmlk :
  memStorLock bv.storage' γs $$ [Hmlock]`), the frame is checked in 2s. Paired: 226 -> 187s, peak memory 25.7 ->
  13.8 GiB. Its 8 siblings with the same bullet (`NewServer`, `NewServerR`, ...) measured no difference: left as they were.
- **`linter.unusedVariables false`** in 8 long proofs on or beside the chain (1-17s of linting each; paired:
  `applyEntryNormal` 151 -> 148s, `WriterIncomingWalkLinked` 80 -> 75s, `EtcdServer__applyAll` 39 -> 31s, ...).

Cold builds on the VM, base then branch: wall 18m46s -> 16m30s, CPU 22h34m -> 21h23m, chain 18m02s -> 15m40s; but the
VM was quieter for the second (mean load 161 -> 115; the untouched modules took 5.2% less CPU, 9.9% less wall), so
the branch's own share is about a minute of wall (NSFG -42s on the chain, the linter ~15s). Fingerprint identical
(150144 lines), `check.py` no FAIL or WARN, `tcb-report --check` and the collections pass.

Tried and dropped: `set_option abstractBullets 20` (and `3`) on `NewServerFreshGuardedLinked`: over 20 minutes
(stopped), against 245s.

Findings, not changed:
- On 384 cores, `vm-build.sh`'s ssh session has a soft `ulimit -n` of 1024; Lake keeps ~3 descriptors per running
  `lean`, and a cold build failed 11 modules with `too many open files` (#91 7759383353). Measured here with
  `ulimit -n 65536` in the command.
- `WriterIncomingWalkLinked`'s 64-75s is 44 `wp_apply`s of ~0.8s each (the continuation's `wp_auto_lc 0` and IPM
  instance search in a ~100-hypothesis context): no hot spot a proof edit removes.
- The remaining kernel time of the `NewServer*` proofs (30-46s each) is spread over the proof (2-8s per 400 lines).

Proposals (outside the skill's constraint; not done):
- **Split etcdserverpb's `Code` `chunk0`** (1m31s, on the chain, -93s of bound if it were 0): `etc/goose.py`'s
  chunking of a large generated package into more, smaller modules; the same for grpc's and client's `chunk0`.
- **The `m1` ladder** (~45 serial linking modules, 8-9 minutes): restructure so that each `*Linked` step depends on
  the lemma it uses rather than on the previous composite (a wider DAG); a proof restructure, for its owners.
- **Cores**: 192 gave the same wall as 384 (22m37s and 23m29s under load, both within 2m of their chains): a
  192-core VM costs no build time until the chain shrinks.
- **Lake's start-up**: 13-51s before the first compile (63k jobs); not measured further.
- **Perennial**: `wp_apply`'s continuation automation (~0.8s a call in large contexts) is now the bulk of the
  longest linking proofs.

## Build performance (2026-12-16, branch `perf/2026-12-16`)

Off lean `b97b481b1bc` (Lean v4.37.0). The VM is a new machine since 12-16 (384 cores; IP 104.154.110.99), so
today's numbers do not compare with earlier runs'.

- **Baseline** (cold `etc/timed-build.py`, `lake clean`, 40 jobs, artifact cache off, VM load ~6 at the start):
  31m59s wall, 15h40m CPU; critical path lower bound 19m20s, through Perennial's `unicode.Orbit` (3m44s) and
  the crash chain `examples/etcd/dist/crash/**` (`m1/NewServerFreshGuardedLinked` 4m00s, 25.7 GiB).
- **One change, `storage/newBackend`** (227s CPU, the slowest module outside the busy areas): its four
  `repeat (any_goals (first | wp_apply … | wp_if_destruct))` loops retried every alternative on every stuck
  path in every round (~36 paths a proof, ~1600 failing `wp_apply wp_Duration`/`wp_Int` at ~0.14s each). Now
  `repeat'` (a path stepped until stuck, a stuck path tried once), `wp_if_destruct` first and the two rare calls
  last. Paired (`lean -j4`): 308s -> 150s (`repeat'`) -> 88s (reorder). Cold build: 227s -> 80s CPU, 117s -> 44s
  wall. The branch's cold build took 35m21s wall and 17h14m CPU, but the other modules took 10.3% more CPU than
  in the base build (VM load from other users), so the totals do not compare. Fingerprint identical (150155 lines).

Findings, not changed (profiles at 100ms):
- SwiftPaxos `master/RunLoop`: 37s of 67s in 33 `omega` calls of up to 2.5s each, mostly "Assuming" (the
  hypotheses `omega` collects from a large context).
- Profiled without a single dominant step: `swift/FastAck` (48s in `wp_auto_lc`), `RecSyncProof`
  (`word` that fails: 38 calls, ~10s), `State__OnDisk` (`instantiateMVars` now 8s, down from 29s),
  the Craq/Hraft codec proofs, `raftNode__start`, WAL `Create`, `modelReadMIMEHeader`, `bootstrapBackend`,
  `BootstrapBackendVseSel`.
- `lean` run directly on `Proof/go_etcd_io/raft/v3/PbMsgDecCore.lean` fails with "Unknown option
  `linter.unreachableTactic`" (line 73), but the file builds under Lake. Not investigated.

## Build performance (2026-12-15, branch `perf/2026-12-15`)

Off lean `0c1383a883d`. One change: the lakefile's `weakLeanArgs` gain `-Dweak.goose.wp.fvAnnot=false`, so
`wp_auto` no longer annotates continuations with their free variables (Perennial's `goose.wp.fvAnnot`, on by
default). A tactic option: the fingerprint is identical (149810 lines) and the kernel checks every proof as before.

- Found in Vr `vsrnetjson.PayloadEnc`: the 11 `wp_auto`s through `jencAny`'s 52-case type switch took 99s with
  the annotation, 36s without (`set_option profiler`); `symSimp false` and `letRun 0` did not help.
- Paired runs on the VM (each module with and without, side by side, `lean -j4`): 47 of the slowest modules
  4856s -> 4425s user (-8.9%): PayloadEnc -49%, SwiftPaxos `client.Unmarshal` -21%,
  `InternalRaftRequest.PbModelDecodeField` -19%, `TableClient` -18%, `etcd3.genFrom` -18%; none slower beyond
  noise; every module elaborates without it.
- Cold timed builds (40 jobs, artifact cache off): base 43m48s wall, 20h32m CPU at VM load ~40; branch 1h04m,
  27h35m at load 245-380 (other users' builds), so the totals do not compare. Against a time-matched control
  (Spec/SpecPlan modules, which run no `wp_auto`), Proof modules took 3.1% less CPU (about -2300s a build), those
  of 20s+ 4.9% less.
- `leanOptions` does not work for it: Lake passes those in the module's setup file, where `weak.` is not
  stripped (PayloadEnc unchanged). `weakLeanArgs` is untraced, so the editor keeps the default; both settings
  elaborate every proof.

Tried and dropped: `linter.unusedVariables false` across a 24-module sample (-0.9%, noise); deleting the
`try wp_auto` lines that always fail (464 in `InternalRaftRequest.PbModelAppend`, 204 in `.PbModelSize`, 32 in
`.PbModelDecodeField`; a scratch timer logged each call): 1-2% each.

Findings, not changed:
- 56% of the build's CPU is in modules under 5s (33,700 of 35,800; Spec 0.8s, Proof 1.5s on average): per-module
  start-up, mostly import loading.
- The type switch is still the costliest `wp_auto` pattern: each failing `TypeAssert2` step re-simplifies the
  rest of the switch (0.1-0.6s a step in `PayloadEnc`). Perennial's `fmt.pp__printArg` (83s) is the same shape.
  A Perennial proposal, not filed.
- `antithesis/check/State__OnDisk`: 29s of one `instantiateMVars` at the end of its 2300-line proof; Gryff
  `PureLc/Vals`: 26s in `vk_fin`'s alternative search.
- After the branch's cold build, 11-15 small modules (bbolt, WAL, `TracedNodeBoot`) were reported out of date by
  `lake build --no-build` (a different set on a second check); an incremental `lake build` rebuilt them. Not
  understood.

## Build performance (2026-12-14, branch `perf/2026-12-14`)

Off lean `ed7284d32ed` (12-13's run landed). Targets from 12-13's build: the generated initializers (`etc/gen-init.py`,
untrusted plumbing) and 12-13's lead in Vr. Three remedies:

- **Rabia `message.Init`** (112s user): 90s was the `wp_auto` after `wp_slice_literal` on the 451-byte gogo file
  descriptor, stepping the array literal's `ArraySet` chain one byte at a time. Now through
  `EtcdGrove.wp_slice_literal_size` (the generator's `pre`; a copy of the lemma Perennial's `strconv` initializer
  keeps private): with the size a numeral, `wp_pures` steps the literal in one step. 112s -> 31s. A scan of every
  translation for slice literals of 40 or more elements found no other long one (51 in etcdserverpb's init, 40 in
  textproto's, both cheap). Perennial could export its lemma (a proposal, not filed).
- **`linter.unusedVariables false` in every generated init**: the linter walked the whole generated proof (rpctypes
  `InitLinked`: 22.6s of 196s). rpctypes 163s -> 144s, v3rpc's `InitLinked` 73s -> 55s.
- **Vr `ipv4port.FromHostPort`** (69s): `oct_fail` searched its five disjuncts in one order, each wrong one a failing
  `word`; traced per call site, each site now passes all five with its own first (`oct_fail using t`). 69s -> 45s.

Cold timed builds on the VM (`etc/timed-build.py`, 40 jobs, artifact cache off, `lake clean`), base then branch:
wall 36m54s -> 36m50s, CPU 20h39m -> 20h51m; the 722 touched modules 1378s -> 1239s user, the untouched 1.0% more
in the second build (the VM), so about -150s of user CPU a build from the branch; the wall follows the total CPU
(40 slots busy). Fingerprint identical (149530 lines); `tcb-report --check` and the collections pass (gates).

Findings, not changed:
- rpctypes `InitLinked` (144s) is still the slowest generated module: ~1700 tactic steps of 40-450ms each in a
  context of up to ~400 hypotheses (128 `wp_GlobalAlloc`s at 0.35-0.45s each over the whole initializer's term),
  22s of kernel, 21s of `processPreDef`/sharing, and one `iframe #` of 10s at the end (`rpctypesInit`'s
  conjuncts against every persistent hypothesis). A restructure of the generated proof, not a tweak.
- `InternalRaftRequest.PbModelDecodeField` (233s user): its time is spread over hundreds of small steps (none over
  300ms below the 52 field cases); 12-13's `word`/`omega` remedies do not apply directly.
- `trace.profiler` with a 20ms threshold on an 1800-line proof did not finish in 15 minutes: profile at 100ms or
  more, and keep outputs outside the vmlake sync dir (the next sync deletes untracked files absent locally).

## Build performance (2026-12-13, branch `perf/2026-12-13`)

Off lean `878acde9a6`. One remedy in 68 codec proofs (`*.PbModelAppend`, `*.PbModelSize` of etcdserverpb,
membershippb, mvccpb, wrapperspb, QuePaxa) and SwiftPaxos `RecSyncProof`: `word` only where it can close the
goal. Found by a scratch timer (not committed): a copy of a module with every `word` replaced by a wrapper that
logs each call's time, outcome and (on success) the hypotheses its proof term uses, run over 145 modules on the
VM. `word` that fails runs every alternative (`bv_normalize` included): 0.3-1.9s a call.

- **Always failing, dropped:** `InternalRaftRequest.PbModelAppend`'s second `all_goals first | (exfalso; word)
  | skip` per field (64 calls, 81s; 12-12 had cleared the first); the `first | (have _g : x.length ≠ 0 :=
  (by word); …) | exact …0…` of the empty-string branches of 26 `*.PbModelSize` proofs (59 `first`s), now
  their second alternative.
- **Failing on one goal of each pair:** after `wp_if_destruct`, `all_goals first | (exfalso; word) | skip` (or
  `| (try wp_auto)`) closed the same goal of the pair at every elaboration and failed on the other (QuePaxa
  `ProposerMessage`: 32 calls, 30s); the `(exfalso; …)` now runs on that goal only (`rotate_left; · …` or
  `· …`; `on_goal` is Batteries', not imported there): 72 sites in 38 files.
- **Over the hypotheses it needs:** where it succeeds, `clear_props_except [...]` or the new
  `clear_props_except? [...]` (`Proof/github_com/mit_pdos/etcd_grove/ClearPropsLenient.lean`: keeps those of
  the listed names that are in the context, for a step elaborated in several contexts under different names).

Paired one-file runs on the VM (base and branch side by side, user CPU, two rounds; in the commit messages):
`InternalRaftRequest.PbModelAppend` 287 -> 201s and 394 -> 297s, QuePaxa `ProposerMessage.PbModelAppend` 159
-> 113s, the 49 files of the last batch 1012 -> 813s; about -330s of user CPU a round in all. Cold timed builds
on the VM (`etc/timed-build.py`, 40 jobs, artifact cache off, root and packages cleaned), base then branch, on
a quiet VM (system CPU 2.4h, against 43.7h at load 110-330 on 12-12): wall 43m29s -> 35m04s, CPU 24h44m ->
19h35m (user 22.3h -> 17.6h). The modules the branch does not touch took 20.7% less user CPU in the second
build, so most of that is the VM; the 69 touched modules went 1951 -> 1025s, about 520s below what the
untouched modules' ratio predicts. Fingerprint identical (148564 lines: 313 axioms, 140605 definitions, 9083
roots); `tcb-report --check` and all 88 collections pass.

Findings, not changed:
- `rpctypes.InitLinked` (207-256s user, third slowest of this repository) is generated by `etc/gen-init.py`
  (out of reach of a proof-only change): its 70 `wp_GlobalAlloc` steps and the long `mem_tac` lists; a
  generator change is a proposal.
- Vr `ipv4port.FromHostPort`: 27s of failing `word` inside the `oct_fail` macro's disjunct search
  (`first | (left; left; word) | …`); swapping a `first | (exfalso; word) | assumption` measured no gain.
- On a quiet VM a cold build is 43.5 minutes; its critical path is 10m41s of compiling and 32m47s waiting
  for a job slot (all 40 busy), so the wall time follows the total CPU.

## Build performance (2026-12-12, branch `perf/2026-12-12`)

Off lean `34d0f302bf`. Three proof-only commits, all one remedy: `word`/`omega` over the facts their proofs use
(`(clear_props_except [...]; word)`, `omega_only [...]`, `OmegaOnly.lean`), placed by a new scratch tool (not
committed): a copy of a module with `word`/`omega` replaced by a wrapper that times each call and, over 150ms,
reads the propositional hypotheses its proof term mentions and re-times the call with the others cleared (two
runs per site, where the 12-10 greedy clearing ran one per hypothesis).

- **`InternalRaftRequest.PbModelAppend`** (the build's slowest module of this repository, 398s user CPU): its 64
  `first | (exfalso; word) | skip` after each field's `wp_if_destruct` ran `word` over 113-115 hypotheses, on the
  branches it closes (1.1-1.8s each) and on those it fails on; now over the six it needs. Paired: 360s -> 239s.
- QuePaxa `ProposerMessage_Proposal.PbModelAppend` (96, 118s -> 76, 95s), `RecorderResponse.PbModelSize` (47, 81s
  -> 44, 70s), `ProposerMessage.PbModelAppend` (151, 166s -> 147, 161s); Hraft `Raft.appendEntries`, PorcupineDag
  `computeFirstUnk`, mvccpb `Event.PbModelSize`, Rabia `ConsensusObj.Marshal`, Vr `PayloadDec` (2-5% each).

Paired one-file runs on the VM (`lean -j4`, base and branch side by side, user CPU, two rounds) are in the commit
messages: the nine modules about -160s a round. Cold timed builds on the VM (`etc/timed-build.py`, 40 jobs,
artifact cache off, `lake clean`), base then branch: wall 1h47m -> 2h46m, CPU 64h26m -> 103h18m (user 20.7h ->
23.9h, system 43.7h -> 79.4h). The totals measure the VM: the land queue ran the VM at load 110-330 during the
second build, the modules this branch does not touch took 15.6% more user CPU in it, and the nine touched modules
1112s -> 1139s. Fingerprint identical (147772 lines: 313 axioms, 139961 definitions, 8935 roots); `tcb-report --check` and all 87
collections pass.

Findings, not changed:
- **System time is two thirds of a full build's CPU on the VM, and moves with the VM's load.** A module compiled
  alone has little (Rabia `Command.Marshal`: 21.3s user, 0.3s system; `StatusResponse.PbModelIsNil` 0.6s, 0.2s);
  in the base build 27.4s, 43.5s and 0.8s, 3.9s; over the build 20.7h user, 43.7h system, then 79.4h in the
  second build (and only 4.4h of system in its first 14834 modules against 17.5h in the base's). The 12-11 builds
  totalled 21-22h. Compare builds by user CPU, or find the contention (40 concurrent `lean`s mapping the same
  `.olean`s?) on a quiet VM; it is the largest lever on the VM's wall time, and not a proof's.
- **The 12-11 lead (a `macro`/`syntax` declaration costs seconds) is not CPU.** A command that changes the parser
  (`macro`, `syntax`, `notation`), and `structure`/`class`, waits for every earlier theorem's asynchronous proof
  (`trace.profiler` books the wait as "applying [tactic_parser 1000]"); `def`, `instance` and `@[simp] theorem`
  do not. A test file: a theorem whose proof sleeps 4s, then a `local macro`: the macro's command 4.38s, user CPU
  0.48s. So a mid-file `macro` only serializes the proofs around it (Gryff `PureA/Exec`: about 24s of 53s wall
  blocked), which the build does not feel: it keeps its 40 jobs busy, its wall bounded by total CPU (one compile
  or none 3% of the wall). Worth it only for a module on the critical path's tail.
- Profiled, not changed: Gryff `Wire/Proof` (`Gryff1`, `Gryff2`, `Slices`, `SlicesM`: their time is Perennial's
  `wp_auto_lc` inside `repeat`), the `unfold stepX at h; X_close h` steps of Gryff `PureA`/`PureP` (10-14s
  each), `InternalRaftRequest.PbModelDecodeField` (226s user: `wp_auto_lc` 42s, the kernel 16s) and
  `PbModelSize` (136s). Tried and dropped: the same clearing in `time/AddMonoInterim`, PorcupineDag `newChains`,
  Rabia `Command.Marshal` and `Msg.Marshal` (no gain in a paired run).

## Build performance (2026-12-11, branch `perf/2026-12-11`)

Off lean `2c9e2ede02`. Targets from the base cold build's slowest modules, not touched by an active branch,
profiled with `trace.profiler` (the steps over 0.5s, by module) on the VM. Six proof-only changes in the parts
`Epaxos/` (and its copy `EpaxosStar/`, regenerated by `etc/copy-part.py`), `Net/` and `Gryff/`:

- **A bare `rfl` that unfolded in a bad order.** `PARModel.hPAR_main` closed the model's `hPreAcceptReply`
  let-chain against the `parFast`/`parSlow`/`parLb*` decomposition by `rfl`: 39s of the module's 40s. With the
  twelve `par*` definitions unfolded first, the module takes 0.5s.
- **A failing `first` alternative that fails slowly.** Epaxos's `good_close` (OutsWfProof) and `nr_close`
  (NoneRec) try `exact startPhase1_good …`/`exact startPhase1_NR …` on every leaf of a handler's if-tree; on
  the leaves that are not a `startPhase1` call each attempt failed only after unfolding (5-10s an attempt).
  Under `with_reducible` the mismatch is found at once: 40s -> 6s, 27s -> 5s.
- **Facts re-elaborated inside `all_goals`.** `HandlePreAcceptReply`'s `hlf5`/`hF` were elaborated four
  times per branch (the nested `all_goals`), each conjunct's check unfolding `parLb4` (0.4s a conjunct);
  now three lemmas, proved once (135s -> 90-105s).
- **A metavariable where the slice is known.** `modelReadMIMEHeader`'s `mh_ins` (12 expansions) split the
  value slice with `ownSlice_slice t (kv2.len - (i + W64 1)) _`: the bounds proof unified `?s.len` with
  the subtraction, 3.3s a call; the slice is now named (126s -> 97s).
- **`omega`/`word` over the whole WP context** (yesterday's remedy, `omega_only`/`clear_props_except`):
  Epaxos `serveConn` (10 calls) and `closestPeers` (5), Gryff master's ping-loop invariants (4).

Paired one-file runs on the VM (`lean -j4`, user CPU, base and branch side by side) are in the commit
messages. Cold timed builds on the VM (`etc/timed-build.py`, 40 jobs, artifact cache off, root and every
package cleaned), base then branch: wall 37m32s -> 38m09s, CPU 21h09m -> 22h04m; the modules this branch does
not touch took 4.8% more CPU in the second build (the VM's load), so the totals measure the VM; the 10
touched modules 648s -> 348s. Fingerprint identical (147032 lines), `tcb-report --check` and every
collection pass.

Tried and dropped: `Prom.ack` for `.ack` in raft `Protocol/Refinement`'s list literals (the trace profiler
showed 3-17s failed elaborations of `.ack …` against `?m`; paired runs: no change, the time was not real);
`omega_only` at serveConn's four slice-store goals (they need a `sint.nat` fact from the context) and at
swiftpaxos master `RunLoop`'s bound sites (no gain on the four that compiled). Profiled, not changed:
`State__OnDisk` (17s instantiating the proof term, 13s kernel), vsr `PayloadDec`, QuePaxa
`ProposerMessage__PbModelAppend`, SwiftPaxos `FastAck` (spread over many steps). Note: `check.py` allows only
`Proof/…`, not a part's `<Part>/Proof/…`, so it FAILs every path of this branch (all are in parts).

Open: declaring a `macro`/`syntax` costs seconds in some modules (`applying [tactic_parser 1000]`/
`[term_parser 1000]`: 6-9s for the first macro of several Gryff `Pure*` modules, 7.5s for Exec's one-line
`asm` term macro; 21 such declarations over 0.5s in 106 profiled modules, 74s). Worth measuring why
(the parser tables rebuilt per module?) and whether moving the macros to a small shared module helps.
`trace.profiler`'s per-step times overcount (nested macro steps, parallel declarations, and failed
elaborations whose time was not spent): confirm each candidate by a paired run.

## Build performance (2026-12-10, branch `perf/2026-12-10`)

Off lean `a4ef4f3437`. Where the CPU goes: profiler categories of 160 main-tree proof modules sampled by CPU
(`lean -Dprofiler=true`, 2230s): tactics 29%, the kernel 17%, Iris proof-mode instance search 16%, other instance
search 8%, `simp` 7%, imports 5%, linting 4%. Within the tactics, `omega` and `word` calls over large contexts were
the one pattern found that a mechanical change removes:

- A timing wrapper around `omega` (and one around `word`), compiled into scratch copies of the 800 main-tree proof
  modules of most CPU (not committed), logged every call over 0.1s with the hypotheses its proof uses, then cleared
  hypotheses greedily while the call still succeeded. `omega` over 0.1s: 125s in the first 200 modules, 12s in the
  next 600; `word` over 0.2s: about 190s.
- `os`'s long-write proofs (`OffLong`, `WriteLong`, `WriteLongStep`, `WriteChunks`, `File__WriteAtExt`) and
  `bboltfs.DB.init`: 32 `omega` calls are `omega_only [...]` over the facts each needs (one took 8s with 114
  hypotheses; with `hA'd` alone, 8ms).
- New `clear_props_except [h₁, …]` in `OmegaOnly.lean` (`omega_only`'s clearing step alone): 85 slow `word` calls
  in 18 files are `(clear_props_except [...]; word)` (base64 `Encoding.Decode`/`Encode`, `WatchResponse` and
  `MemberAddResponse.PbModelAppend`, `net/url.escape`, `sort.symMerge`, `io.ReadAllScratch`, bbolt `Allocate` and
  `Mergepgids`, cache `Cache.Get`, k8s `store.GetList`, ...).

Paired single-file runs on the VM (`lean -j4`, base and branch side by side, two rounds, user CPU): the 24 modules
510s -> 357s. Cold timed builds on the VM (`etc/timed-build.py`, 40 jobs, artifact cache off, root and every
package cleaned), base then branch (before the merge of `origin/lean`): wall 35m08s -> 34m25s, CPU 20h02m -> 19h46m;
the modules this branch does not touch took 1.1% less CPU in the second build, so the totals mostly measure the VM;
the 25 touched files 622s -> 430s. Fingerprint identical (322 axioms, 138386 definitions, 8859 roots).

Profiled, not changed: `bbolt_etcdapi.oneShot` (38s; two `simp_all` 8.7s), raft tracecheck's `CheckTrace` (a `word`
site run in two contexts with different names), `stream__receive`, `State__OnDisk`, `NewTraceWith` (their slow
`word` calls use shadowed hypotheses), `raftNode.start` (21s of 70s in Iris proof-mode instance search). Open: the
16% of CPU in Iris proof-mode instance search is the largest category left (Perennial's tactics, not this
repository's proofs); `DeleteRangeResponse__PbModelSize`'s `wp_join` after `Deleted` (yesterday's) still open.

## Build performance (2026-12-09, branch `perf/2026-12-09`)

Off lean `de0fbcadab`. Three proofs of bbolt's commit path and `os`, none touched by an active branch:

- `Tx.writeMeta` (43s of CPU in the base cold build, 29s of it the kernel's check of the one theorem): bisected by
  truncating the proof, all of the kernel's time was the non-crash branch's `WriteAt` precondition, closed by a bare
  `iframe` (the same bullet in the crash branch was cheap). Framing the six resources by name (`iframe Hfo Hsl Hfd Hm
  Hxs Hc`) gives a term the kernel checks in under a second.
- `Tx.write_ext_gen` (`Commit/WriteExtRun.lean`, 66s): five `omega` calls in the chunk step, each run twice (one per
  chunk-size branch), read the whole loop context; now `omega_only [...]` over the facts they use (`Hcs`, `Hwlt`,
  `hcin'`, `hsz3e`, the size bounds).
- `os.File.ReadAt` (38s): `readat_tail`'s `hcl'` (expanded twice) ran `omega` over the loop context (20s of a
  profile); now `omega_only [hkl, hdrop, hcl, hxl, hk]`, the goal read off a `trace_state`.

Paired single-file runs on the VM (`lean -j4`, base and branch alternating, two rounds, user CPU): `writeMeta` 33.4s
-> 4.8s, `WriteExtRun` 49.1s -> 36.3s, `File__ReadAt` 28.2s -> 17.9s: 111s -> 59s.

Cold timed builds on the VM (`etc/timed-build.py`, 40 jobs, artifact cache off, root and every package cleaned),
base then branch: wall 34m25s -> 41m25s, CPU 19h43m -> 23h02m, but the modules this branch does not touch took 16.9%
more CPU in the second build (19.69h -> 23.01h: up to four other builds on the VM), so those numbers measure the VM;
the three modules 147s -> 91s of CPU in them. Fingerprint identical (322 axioms, 138271 definitions, 8850 roots).

Profiled, not changed: `raftNode.start` (85s; 26s in 87 `wp_auto` steps, 15s kernel), `NewTraceWith` (103s; spread
over its case splits, 10s kernel), antithesis `State.OnDisk` (113s; 23s `instantiateMVars`, 16s kernel: a split into
lemmas), `watchGRPCStream.run` (79s; 15s kernel), `StatusResponse__PbModelSize` (72s; already joined, its time in
`first` alternatives and `wp_join`), `DeleteRangeResponse__PbModelSize` (39s; the element loop is proved once per
`Header`/`Deleted` case: a `wp_join` after `Deleted` would halve it), `Encoding.Decode` (51s; ~15s in `word` calls
over the whole context), `serverWatchStream.sendLoop` (its profile ran to 4.6 GB). Left: a bare `iframe` whose term
is costly for the kernel may be elsewhere too (the kernel's share is 15-30% in the proofs above).

## Build performance (2026-12-08, branch `perf/2026-12-08`)

Off lean `903467386c`. The protobuf field-dispatch proofs (`*__PbModelDecodeField`, 119 modules, 1381s of CPU in the
base cold build) split on every `if num == K && typ == T` and try each field's alternative in turn (`all_goals first
| ...`), each guarded by `have hN' : N = K ∨ ... := by word`. Most guards fail, and a failing `word` costs about 0.4s
(its preprocessing walks the whole context, the file's 14-65 `hw` facts included): the profile of `Compare`'s proof put
23s of its 65s of tactic time in failed alternatives. In 94 of them (all but raft's, whose `RaftTla/` copies are outside
`Proof/`, and `InternalRaftRequest`'s, under the lease work) and in `RequestOp`/`ResponseOp__PbModelDecode`, the guards
(`hN'`, `hT'`, the inner `have e : N = K`) are now `by simp only [hw…] at hN; omega`: the `hw` facts turn
`hN : uint.nat (W64 K) = N` into `K = N` (and fail at once where `num` is not a literal), and `omega` closes or fails at
once; the rest of each proof is unchanged (`/shared/tmp/perf-2026-12-08/guard.py` made the
edit).

Cold timed builds on the VM (`etc/timed-build.py`, 64 jobs, artifact cache off, every package cleaned), base then
branch: wall 35m21s -> 33m44s, CPU 21h45m -> 20h36m, but the modules this branch does not touch took 4.9% less CPU in
the second build (21.47h -> 20.41h: the VM's load), so those numbers measure the VM; the 96 modules 1046s -> 726s of CPU
(`Compare` 88.6 -> 43.6s, `StatusResponse` 98.0 -> 53.0s, `RangeRequest` 46.3 -> 33.1s, `WatchCreateRequest` 39.4 ->
27.5s, `WatchResponse` 36.9 -> 23.8s, `RequestOp__PbModelDecode` 59.5 -> 41.9s, `ResponseOp__PbModelDecode` 49.3 ->
37.6s). Fingerprint identical (322 axioms, 138255 definitions, 8849 roots).

The critical path (15m39s with unlimited cores) is 14m compiling and 21m Lake idle; its compiles over 30s are
Perennial's `unicode.Orbit` (5m06s) and `NewServerR` (2m43s, under active development). Profiled, not changed:
antithesis `State__OnDisk` (148s; no failing alternatives: 17s `instantiateMVars`, 13s kernel, 5s sharing, 4s the
unused-variables linter, the rest spread over its 2350-line proof: a split into lemmas is the remedy). Left: raft's
`ConfState__PbModelDecodeField` (52s, and its `RaftTla/` copy), `InternalRaftRequest__PbModelDecodeField` (192s, same
pattern), `StatusResponse__PbModelAppend`'s `hkv` guards.

## Build performance (2026-12-07, branch `perf/2026-12-07`)

Off lean `9ceeefeb83`. Three etcdserverpb proofs that re-proved the rest of the function on every field's
case split now join after each field (`wp_join`), as PutRequest's (12-05) and StatusResponse's/WatchResponse's:
`DeleteRangeRequest__PbModelSize` (both triples; the `pbSz_*` steps of `PbSizeStep`), `AuthUserAddRequest__PbModelAppend`'s
`wp_proof` (the bytes so far; lemma `authUserAddReqSubFresh_uao3`) and `AuthUserAddRequest__PbModelMergeFrom` (the merged
content so far, `authUserAddReqMergeAt c cs k` with its four unfolding lemmas, proof-local). Each file alone on the VM
(`lean -j4`, CPU): 39.0s -> 6.5s, 72s -> 24-36s (the rest is `wp_proofFail`, unchanged), 73-100s -> 4.5s.

Cold timed builds on the VM (`etc/timed-build.py`, 64 jobs, artifact cache off, `lake clean`), base then branch, redone after
the VM's restart (load 195-305): wall 1h00m -> 43m07s, CPU 29h03m -> 25h58m, but the modules this branch does not touch took
10.4% less CPU in the second build (28.98h -> 25.96h: the VM's load), so those numbers measure the VM; the three modules
277.0s -> 55.4s of CPU. (The first base, before the outage, was 39m56s / 25h18m.) Fingerprint identical (323 axioms, 138158
definitions, 8831 roots).

Tried and dropped: `storage/newBackend` (187s CPU; 96s in the IPM's typeclass search over 54 paths): clearing the 50 unused
`ServerConfig` field hypotheses gained nothing; joining its four config `if`s is the candidate. Left: QuePaxa's
`ProposerMessage__PbModelAppend` (220s, outside the main tree's `Proof/`), `Lease__PbModelSize` (45s).

## Build performance (2026-12-06, branch `perf/2026-12-06`)

Off lean `539aa9d7ae`. The costliest proof of this repository's own in the base cold build was `PbRangeRequestWire`
(293s of CPU, 5m12s wall; not on the critical path): the profile put 165s in one `omega`, `known_rangeReq`'s
`constructor <;> intro h <;> omega` over the 13 fields' `num = k ∧ wt = w` disjunctions (with a `maxHeartbeats`
raise to fit), and 4.9s more in processing its proof term. Both sides are now split into their cases by `rintro`
patterns, each closed by `decide` once the variables are substituted. The same in the three other `known_*` lemmas
whose `omega` showed in a profile (`known_cmp` 6.5s, `known_watchCreateReq` 3.1s, `known_watchResp` 2.6s); the other
schemas' `known_*` are under 1s. Each file alone on the VM (`lean -j4`, wall/CPU): `PbRangeRequestWire` 174.7s/176.9s
-> 2.1s/4.2s, `PbCompareWire` 7.95s/9.35s -> 2.19s/3.25s, `PbWatchCreateRequestWire` 4.65s/5.83s -> 2.23s/3.43s,
`PbWatchResponseWire` 4.79s/7.33s -> 3.75s/6.73s.

Cold timed builds on the VM (`etc/timed-build.py`, 64 jobs, artifact cache off, `lake clean`), base then branch: wall
44m01s -> 39m50s, CPU 27h39m -> 25h47m, but the modules this branch does not touch took 6.4% less CPU in the second
build (27.50h -> 25.73h: the VM's load), so those numbers measure the VM; the four modules 331.8s -> 18.9s of CPU.
Fingerprint identical (323 axioms, 137224 definitions, 8755 roots).

Profiled, not changed (no single hotspot: time spread over many `word`/`omega`/`bv_normalize` calls, type checking and
the IPM's typeclass search): `InternalRaftRequest__PbModelAppend` (383s CPU, generated), `__PbModelDecodeField` (207s),
`WAL__ReadAll` (215s; 39s interpretation, 25s type checking), antithesis `State__OnDisk` (184s), `wal/Create`,
`StatusResponse__PbModelDecodeField`, `StatusResponse__PbModelSize`, `InternalRaftRequest__PbModelSize`,
`AuthUserAddRequest__PbModelAppend`. Left: QuePaxa's `ProposerMessage__PbModelAppend` (220s; its 16 field-presence
paths each re-prove the elements' loop, a `wp_join` candidate, but outside the main tree's `Proof/`) and raft's
`PbConfStateDec` (17s, with copies in the parts).

## Build performance (2026-12-05, branch `perf/2026-12-05`)

Off lean `79cdf1bf03`. The three costliest proofs that no active branch touched were `PbModelSize` proofs
of #37's S4.1 (PutRequest 5m42s CPU, KeyValue 3m29s, ResponseHeader 1m50s in the base cold build): each
case-split on every field in turn (`all_goals wp_if_destruct` six times), so the rest of the function and
the size arithmetic were proved once per combination of present fields (64 paths, twice where both the
cached and the uncached path reach the fields; the profile's time was spread over those copies). They now
join the running size after each field (`wp_join ... at next`, as the generated `InternalRaftRequest` size
proof does), the step lemmas shared in the new defs module `etcdserverpb/PbSizeStep.lean` (`pbSz_*`).
Each file alone on the VM (`lean -j4`, wall/CPU): PutRequest 231.7s/429.9s -> 6.3s/10.5s, KeyValue
245.7s/251.5s -> 5.3s/5.4s, ResponseHeader 94.3s/133.9s -> 4.9s/6.7s.

Cold timed builds on the VM (`etc/timed-build.py`, 64 jobs, artifact cache off, `lake clean` of every
package), base then branch: wall 36m03s -> 34m54s, CPU 21h59m -> 21h46m; the three modules (and the new
one) 661s -> 26s of CPU; the modules this branch does not touch 21.752h -> 21.719h (-0.15%: the load was
the same). Fingerprint identical (327 axioms, 135756 definitions, 8723 roots).

Diagnosed, not changed: at 64 jobs the build averages 32 compiles running (31 at 40 jobs on 2026-12-04),
37 of 192 cores busy, and the critical path is 13-16 minutes compiling and 20-22 idle (its steps under
2s wait 20-65s each, with half the slots free), so the idle time is not slot waiting: Lake's own work
between compiles (73.9k jobs for 36.5k modules) bounds the wall; a build-configuration and Lake question
(#75). Modules under 2s are 38% of the CPU (8.35h). The same case-split pattern remains in smaller proofs
(`StatusResponse__PbModelSize` 79s, `AuthUserAddRequest__PbModelAppend` 79s and `__PbModelMergeFrom` 76s,
QuePaxa's `ProposerMessage__PbModelAppend` 167s and `_Proposal__PbModelAppend` 88s, `DeleteRangeRequest__PbModelSize`
37s, ...); the critical path's tail (`authlease.run` 60s, `authN.run` 33s, `DispatchKVL` 43s) has no step above
1.2s (13s of `iframe #` in `authlease.run`, 0.5-1.2s each; 13s of `wp_if_destruct` in `DispatchKVL`).
`NewServerR` (3m27s, on the critical path) is under active development.

## Build performance (2026-12-04, branch `perf/2026-12-04`)

Off lean `2ef9572937`. A `macro` command (`local` or not) waits for every proof above it in the file to finish
before it is elaborated (it compiles its expansion function), so a macro placed between two long proofs runs
them one after the other. In nine modules the tactic macros were moved, unchanged, before the first proof
(no proof above them named them): Craq `CodecProof` (six macros, `dec_fail` and `item_close` among them: the
waits diagnosed on 2026-12-03) and `CodecSrvProof`; `EtcdServer__apply` and `EtcdServer__applyEntryNormal`
(the `On` proof's macros sat between `wp_proofOff` and `wp_proofOn`); the net/rpc codec proofs of Epaxos (and
EpaxosStar's copy, `etc/copy-part.py`), SwiftPaxos's swiftnet, Gryff's `Rpc` and rpcdriver.

Measured on the VM (load 100-600). Each file alone (`lean -j4`, base and branch, two rounds; the last four in
pairs run at the same time), wall: Craq `CodecProof` 69.6 -> 58.1s, 92.3 -> 79.3s; `CodecSrvProof` 67.9 -> 63.7s,
74.9 -> 59.9s; `EtcdServer__apply` 89.5 -> 58.2s, 72.7 -> 55.1s; `applyEntryNormal` 171 -> 122s (166 -> 177s at a
load jump), paired 200 -> 178s, 142 -> 116s; Epaxos 37.6 -> 27.9s, 43.0 -> 33.4s; Gryff 39.3 -> 28.4s, 36.6 ->
29.2s; rpcdriver 24.7 -> 19.4s, 22.0 -> 17.8s; SwiftPaxos 51.0 -> 40.3s, 33.0 -> 26.1s; CPU unchanged. In the cold
timed builds (40 jobs, artifact cache off, packages cleaned), the nine modules' wall 703 -> 538s; the whole build
52m30s -> 51m00s wall, 28h53m -> 27h16m CPU, but the modules this branch does not touch took 5.6% less CPU in
the second build (the load), so those numbers measure the VM, not the change (the module wall saved, divided by
the ~31 compiles running on average, is a few seconds of build wall). Fingerprint identical (333 axioms, 133670
definitions, 8662 roots).

Tried and dropped: `EtcdServer__run`'s two macros (43.8 -> 42.4s, 64.9 -> 63.0s: the proofs above them are short).

Diagnosed, not changed: the build is slot-bound at Lake's 40 jobs (`vmlake`'s default; 30.9 compiles running on
average, 33 of 192 cores busy; on the critical path 14 of 52 minutes compiling, 38 waiting for a slot; the
import-chain bound 21m26s), so on the VM more jobs (`vmlake -j 64`, its cap) would cut the wall more than any
proof edit: a build-configuration question for the VM's users, not a repository change. Modules under 2s
(mostly import loading) are ~31% of the build's CPU (8h of 25h on 2026-12-03). The new heavy modules of #37's
active pb37 work (`PutRequest__PbModelSize` 9m CPU, `KeyValue__PbModelSize` 5m, `PbRangeRequestWire` 4.5m) are
left to their owners.

## Build performance (2026-12-03, branch `perf/2026-12-03`)

Off lean `d40b22a617`. Cold timed builds on the VM (`etc/timed-build.py`, Lake's artifact cache off, 40 jobs,
`-j4` per `lean`), base then branch: wall 41m32s -> 53m46s, CPU 22h53m -> 25h35m, but the VM's load went from
~150 to 340-500 between them (the other sessions' builds): the modules this branch does not touch took 12% more
CPU in the second build, so the whole-build numbers measure the load, not the change. Per module (CPU, base ->
branch, the latter under the higher load; trace.profiler on the VM for the culprits):

- **gryff wire codec** (`Gryff/Proof/gryff/Wire/Proof/Lemmas.lean`): the load/store macros (`u1_wload`,
  `u1_wstore*`, `u1_wload_b`, `u1_wload_deps`) closed each index bound `0 ≤ i ∧ i < n` (literals) with `try word`,
  ~0.35s per access (`word_fast` failing first, then `word`); now `u1_bound` (`first | decide | word`). `Slices`
  147s -> 101s, `SlicesM` 148s -> 106s, `Gryff2` 147s -> 115s, `Gryff1` 123s -> 105s; in an incremental build at
  the base build's load `Slices` 84s, `SlicesM` 83s, `Gryff2` 104s.
- **rabia `ConsensusObj.MarshalToSizedBuffer`**: `sl.len - iv = W64 (encObj o).length` was `word` over the
  whole proof context (102s, one `omega`), the proId field's index after its varint and tag two more (7-8s each);
  each is now a private lemma (`sub_len_eq_of_suffix`, `sub_varint_tag_nat`) proved by `word` from the facts it
  needs. The proof's elaboration 206s -> 66s; the module 179s -> 124s.

Together ~190s of CPU at the higher load (~280s scaled by the unchanged modules' 12%), about 0.2-0.3% of the
build. The fingerprint (every root statement, the definitions they reach, the axioms) is identical to the base's;
`check.py` FAILs only the parts' paths (`Gryff/Proof/`, `Rabia/Proof/`: it allows only the main tree's `Proof/`;
with the part roots allowed it passes, one WARN: the macro `u1_bound`, a `first` of `decide` and `word`).

Diagnosed, not changed: Perennial's `Proof/unicode/Orbit` (5m, 43 GiB) and `initialize` (4m, 40 GiB) are the
build's two heaviest modules and its peak memory (a proposal for Perennial); `Vr/.../PayloadDec` (no step above
3s: 56 small `omega`s 20s, `wp_auto_lc` 35s), SwiftPaxos `client/Unmarshal`, `TableClient`, `FastAck`,
`RecSyncProof`, `FillAckN`, gryff `NewReplica` (no `omega` above 2s; kernel 9-16s each). Craq `CodecProof`'s
`macro`s (`dec_fail`, `item_close`) wait 29s and 63s for the proofs above them (a `macro` command blocks on the
pending async proofs): wall only, not CPU; moving them to the top of the file would let the proofs run in parallel.
The remaining cost of the gryff wire proofs is `wp_apply`'s `wp_auto_lc` (~0.05s per call, Perennial's).

## Build performance (2026-12-02, perf-build)

Branch `perf-build/2026-12-02`, off lean `243def9886`. Cold timed builds on the VM (192 cores, shared:
the other sessions' jobs ran alongside), base vs branch: wall 20m59s -> 19m01s, CPU 25h00m -> 24h10m,
peak compile memory 20.7 GiB (Epaxos `RunLoop`) -> 10.7 GiB (Gryff `Server.MasterRun`). The fingerprint is
the same; `etc/tcb-report.py --check` and the collections pass. Each fix, the module in the two cold builds
(wall, CPU, maxrss); the culprit from `trace.profiler` (`lake lean FILE -- -Dtrace.profiler=true`):

- **Epaxos `master.RunLoop`** (and EpaxosStar's copy, by `etc/copy-part.py`) 223s/204s/20.7 GiB -> 40s/34s/2.2 GiB:
  eight `word`s in the dial and first ping loops (136s of 157s; one `rw [hldl'] at Hldl'; word` 52s): the
  index bounds now from `succ_bounds`/`sintZ_lt_of_toNat` (the later loops' lemmas) and `succ_nat`, `toNat_lt_nat`.
- **Gryff `X.ExecCmds`** 182s/186s/20.4 GiB -> 32s/34s/3.0 GiB: about twenty `simp only [sint.nat, sint.Z] at *; omega`
  and `omega` in the executor loop (4-32s each), now `idx_bound`/`toNat_lt_nat` on the loop's bounds.
- **bbolt `Commit.WriteExtRun`** 230s/221s/11.0 GiB -> 87s/97s/4.7 GiB: `unfold pwSize; split <;> omega` (74s),
  the chunk offset's sign (21s) and the outer invariant's bounds at the inner loop's exit (22s), now `omega_only`
  with the facts each needs and `wr_toInt_nonneg`.
- **Hraft `check.Within.Cfg`** 183s/164s -> 29s/33s: in `logDelete_cfg`, `cfg_close`'s `storeEntries` alternative
  failed only after ~4.2s on each of 24 goals; the theorem tries `deleteSuffix`'s first.

Diagnosed, not changed: `NewServerR` (the critical path's longest step, 3m10s; kernel 39s, spread over
`wp_auto_lc`s: off-limits, the bootstrap work); `rpctypes.InitLinked` (4m, generated by `etc/gen-init.py`: linting
20s, kernel 19s, `iframe #` 7.6s) and Rabia `message.Init` (3m, generated: one `wp_auto_lc` after a byte slice literal,
59s), both proposals for the generator; `modelReadMIMEHeader` (spread over `mh_loop`/`mh_after`, ~5s per
`icases (ownSlice_slice …)`), `HandlePreAcceptReply` (eight 4s `exact`s of `lbFields` records), `WAL__ReadAll`,
`State__OnDisk`, SwiftPaxos `FastAck`/`RecSyncProof` (no step above 5s but the macros themselves), `DispatchKVL`,
`authlease.run` (no culprit above 3s). `.claude/skills/proof-perf/check.py` allows only `Proof/` at the root: it
FAILs the parts' proofs (`Epaxos/Proof/`, ...); with the part roots allowed it passes.

## Build performance (2026-12-02, CodecReport)

Branch `perf-codecreport/2026-12-02`. `Hraft/.../antithesis/CodecReport.lean` (generated by
`etc/hraft-codec.py`) took 17-21 minutes alone (20m01s in the v4.36 pin bump's timed build) and bounded the
whole build's critical path. `trace.profiler` (VM, v4.34.1): 1175s of its 17m19s were one proof,
`wp_rpcDec_t54_enc` (`check.Event`'s decoder, 27 fields), and in it three steps: the side condition of
`rw [getTag_encStr aN _ (by …)]` for the string fields a2 (727s), a3 (358s), a6 (44s). The side condition,
`(X ++ rest).length < 2 ^ 64`, was `simp only [List.length_append, List.length_cons] at *; omega`: `simp at *`
split the lengths of every long byte list in the context, and `omega` compared its atoms by unification
(a failing `isDefEq` on `(encStr a2).length + …` took the whole 727s). The generator's `SIDE` now proves it
from the slice's length `hlT.1` and `BitVec.toInt_lt` (`word` there took up to 9s on the later fields), closed
by `with_reducible exact` when the lists agree, with the old tactic as fallback; it is shared by every
generated decoder (the kit's and the deployment's `CodecDec`, `CodecApi` too).

- `wp_rpcDec_t54_enc` 1175s -> 37s; `CodecReport` 17m19s -> 32s wall (133s CPU; `lake env lean` on the VM,
  imports built). In the branch's timed build it took 38.5s. The kit's `CodecDec`/`CodecApi`: unchanged
  within the VM's noise (41-58s, 16-26s).
- Tried and dropped: splitting CodecReport into six modules by struct. Before the fix the Event decoder's
  module alone took 17m31s (the other five 4-15s each); after it the whole module is ~35s, so the split would
  save ~20s of critical path for five more generated files.
- Proofs only: the proof-perf fingerprint (every root statement, the definitions they reach, the axioms) is
  identical to the base `792cd17375`'s (135132 lines, 0 changed); `etc/gates.sh` passes.

## Build performance (2026-12-02, branch `perf/2026-12-02`): threads per `lean` (#75)

On Lean v4.36.0 (lean `e6f25610a0`). Build configuration only: no source, statement or proof changed, so
every trace and output is lean's (the cone built before the lakefile change stays up to date after it).

**The mechanism.** Lake runs `LEAN_NUM_THREADS` compiles at once: it is a compiled Lean program, whose
task manager reads the variable, and a job holds a pool thread while its `lean` runs. `lean` ignores the
variable: its thread pool is its `-j` (`--threads`), by default the machine's cores (measured on a
16-task program: `-j1` runs serially, `LEAN_NUM_THREADS=1` still in parallel; `lean` takes the last
`-j`). So vmlake's `-j40` ran 40 compiles of 192 threads each (its README says `LEAN_NUM_THREADS` sizes
each `lean`'s pool too: it does not), CI 24 of 24 threads. Lake passes no `-j`; a lakefile's
`weakLeanArgs` (untraced: changing it rebuilds nothing) or `moreLeanArgs` (traced: rebuilds everything)
do. A package-level `weakLeanArgs` reaches every `lean_lib` of the package, the parts included, but not
the dependencies' modules (Perennial, iris, batteries: their own lakefiles).

**Measured on the VM**, the same 51 modules of the `Dsverify Gryff` cone (20 under 5s of CPU, 15-18 of
5-30s, 13-17 of 30-120s, Gryff1, Gryff2 and Vals among them) compiled once per thread count,
interleaved, so each count sees the same load:

| shape | modules of 30s+: CPU (wall) by `-j` | under 30s |
|---|---|---|
| 24 at once on 24 pinned cores (CI's) | 24: 1222s (833s), 4: 1102s (894s), 1: 1091s (1499s) | equal |
| 24 at once, unpinned, load 40-66 (default 192) | 192: 1151s (402s), 8: 981s, 4: 918s (440s), 1: 864s (860s) | +4% at 192 |
| 48 at once, unpinned, load 31-87 | 192: 1539s (561s), 4: 1265s (618s), 2: 1177s (747s), 1: 1091s (1085s) | +7% at 192 |

Yesterday's "doubling" was the 192-thread default under load: on 24 cores at `-j24` the heavy modules pay
12%, on the VM 33-41%; the modules under 30s (two thirds of CI's CPU) pay nothing either way. `-j4`
keeps 61-92% of `-j1`'s saving at 91-93% of the default's speed (the critical path's heavy modules keep
their parallelism). Peak memory: a heavy module's 3.8 GB at the default, 3.5 GB at `-j4`, 3.3 GB at
`-j1`; a cone's summed peak (50 GB on 24 cores) unchanged.

Whole-cone builds (`etc/timed-build.py`, 3400 modules cold, 24 jobs on 24 pinned cores) did not resolve
it: the same build took 2.65h of CPU at load 5-25 (`-j24`: 20.1m wall; `-j2` 2.58h, 20.5m; `-j1` 2.49h,
22.7m, at the same load) and 3.6-4.2h at load 150-430 (`-j4`, twice), so the VM's load moves a cone's CPU
by up to 60% and only interleaved runs measure a 10-20% effect. Its critical path is one module:
`Dsverify/.../antithesis/CodecReport.lean`, 15-16 min alone (16 min of CPU, single-threaded at any
`-j`), the next target.

**Changed:** `lakefile.toml`'s `weakLeanArgs = ["-j4"]` (CI, the VM's builds of etcd-grove, the land
queue's, local ones); `etc/timed-build.py --lean-threads N` (or `$TIMED_BUILD_LEAN_THREADS`) passes
`-j N` last to every compile of every package, overriding the lakefile, for measuring (its record notes
the affinity, `LEAN_NUM_THREADS` and the count). Expected on CI: its 106+660 modules of 30s+ took 16.4h
of 52h CPU (`20261130-011639-1857316`); 10% of it is ~1.6h, ~3% of the build, ~4-5 min of its CPU-bound
wall. To confirm on the next CI timed build. **Proposed, not changed** (shared): vmlake's helper and
README (`LEAN_NUM_THREADS` sizes Lake's pool only; Perennial checkouts still run 192-thread compiles: a
`weakLeanArgs` in Perennial's lakefile, through its workflow, or a `-j` shim like `timed-build`'s).

## Build performance (2026-12-01, branch `perf/2026-12-01`)

From CI's timed build `20261130-011639-1857316` (run 46330340971, lean `ddbfdf8f72`: 28318 modules, 2h30m
wall, 52h10m CPU on 24 cores). Its longest import chain, from the source imports, is about 35 minutes, so
the build is bound by CPU (on the VM at `-j40` too): CPU saved is wall saved. Half of the CPU (25h) is in
the 25k modules under 10s, mostly import loading. The fingerprint of every root statement, the definitions
they reach and the axioms is the same as on lean `8781ffdcc7`. Each change, the module alone on the VM
(`lean --setup`, base and branch interleaved):

- **`jsoncodec.scanNumber`** (`Net/Proof/models_lab/jsoncodec/ScanNumber.lean`) 118s -> 7.8s CPU, 5.1 ->
  1.4 GB: the proof carried every path to the end through `all_goals`, so the exponent's digits were proved
  up to 48 times. Now the sign, the integer part, the fraction and the exponent's sign are each a `wp_join`
  at `snQ`: either it falls through with `j` and the next part's pure fact, or it has returned with the post.
  Only the `e`/`E` split stays, because it is a condition expression.
- **gryff `PureLc/Vals`** 463s -> 231s CPU, 86s -> 42s wall: `vk_fin` split each leaf into six goals, and ran
  `vk_norm` (four `simp only … at *`) and `vk_comp` (a twelve-way `first`) on each. Now `vk_norm` runs once
  before the split, `vk_gnorm` rewrites each goal alone, and each goal tries `vk_comp`'s alternatives for its
  position first.
- **gryff wire `u1_unmarshal_auto`/`u1_marshal_auto`** (`Wire/Proof/Lemmas.lean`) use `first_callee`.
  Measured with `lean -j1` (see below): `Gryff1` 84.9s -> 76.2s, `Gryff2` 109.1s -> 96.0s,
  `N/SliceMarshal` 74.5s -> 68.6s.

In CI's build these modules took ~1700s of CPU. The estimated saving is ~900s (0.5% of the build), plus the
two modules' wall time: `ScanNumber` 474s and `Vals` 249s.

Found, not changed. **Parallel elaboration doubles a module's CPU on the VM.** `Gryff1` took 167-178s of
CPU with Lean's default threads and 76-85s with `-j1`; `Gryff2` took 190-218s and 96-109s. A full build
whose cores are all busy may pay for this. Measuring `LEAN_NUM_THREADS` per `lean` worker against lake's
job count is a proposal for the lakefile, the CI or vmlake, outside a perf branch.
`.claude/skills/proof-perf/check.py` allows only the main tree's `Proof/` (`Proof/.*\.lean`), so it FAILs
a part's proofs (`Dsverify/Proof`, `Net/Proof`). Its `macro` pattern also misses `local macro`.

## Build performance (2026-11-19, branch `perf/2026-11-19`)

On the Perennial `f551a1b46` pin, from the timed full build `20261119-034111-1643293` (6809 modules
compiled, 1h25m wall, 5h34m CPU), no extra full build. The fingerprint of every root statement, the
definitions they reach and the axioms is the same as on lean `1e4cb38613`; `etc/tcb-report.py --check`
and the collections pass. Each change, the module alone (`lean --setup`), before and after:

- **`LeaseRenew`** 118s -> 33s: the forwarding to the leader (`renew_forward`, ~150 lines with the
  context-error switch twice) was expanded four times, after the non-leader branch and after each of
  the leader block's three ways to `Renew`'s `ErrNotPrimary`; `wp_join (Q := fall through with the
  locals and resources | return with `$res0`/`$res1` and the post's facts)` at `if s.isLeader()`.
- **`genFrom`** 101s -> 42s: each store to a field of the 31-field `Input` struct made the struct a
  literal of projections of the previous one (`wp_auto` after `uidOf`: 34s), now flattened after each
  store (`isimp only at «in»`); and the update branch's `repeat' (first | wp_if_destruct | wp_apply
  wp_withPre)`, whose last round failed both alternatives on every leaf, split in three.
- **`NewServerR` no longer imports `NewServer`**: the four declarations it used (`named_blank_clear`,
  the `leadTimeP`/`bemuP` `Fractional` instances, `authHistTie_alloc`) moved unchanged to
  `NewServerShared.lean`, which both import. The two 3-minute modules were in series, two thirds of
  the longest import chain (12m14s: `NewServer` 181s, `NewServerR` 184s, `DispatchKVL` 51s,
  `authN/run` 38s); now side by side (~9m).

Full-build effect: about 2.4 minutes of CPU (0.7%), ~40s of wall on a 4-wide build; the unlimited-cores
bound ~3 minutes shorter. **The build is bounded by `LEAN_NUM_THREADS=4`, not its dependencies**: wall
1h25m against a 12m14s dependency bound. Lake (v4.34.1, no `-j`) runs each module's job as a
default-priority task that blocks on its `lean` child, and the runtime's pool for such tasks has
`LEAN_NUM_THREADS` threads: at most that many compiles at once (the build: 4 peak, 3.7 average); the
children inherit the variable as their own thread count, but a compile's CPU averaged 1.05 cores
(1.09 in `20261119-034100-1413852`). Per-compile peak memory (maxrss), this build and the fmtfix one:
median 1.85/1.35 GiB, p90 2.31/2.14, p95 2.73/2.32, p99 3.03/3.00, max 8.57/8.59 GiB (`NewServerR`,
`NewServer`; 8 resp. 12 modules above 4 GiB); the sum of the running compiles' peaks never exceeded
20.4/20.6 GiB at 4 at once. Found, not changed: `applyEntryNormal.wp_proofOn`'s five `tail_on`
expansions (~7.5s each; a join after `apply.Apply` would need ~40 of the context's hypotheses);
50 `repeat' (first | ...)` loops (mostly rafthttp, with `first_callee` already) whose last round
may fail on every leaf; a `local macro` after a theorem waits for that theorem's proof (the parser
attribute needs the environment): `applyEntryNormal` 23s of wall, no CPU.

## Build performance (2026-10-30, branch `perf/2026-10-30`)

On the Perennial `6da88b280` pin. Cold full builds (`LAKE_ARTIFACT_CACHE=false`, 24 cores, Perennial's
included) of the base `51b0f7adad` and of the branch: wall 55m03s -> 53m09s, CPU 15h12m -> 14h40m;
the 19 modules the branch touches 1757s -> 1193s CPU, the rest is the noise of the untouched modules.
The fingerprint of every root statement, the definitions they reach and the axioms is the same;
`etc/tcb-report.py --check` and every collection pass. What changed, each commit with its A/B
measurement (base and branch versions elaborated interleaved on an idle machine):

- **`first_callee`** (`Proof/github_com/mit_pdos/etcd_grove/FirstCallee.lean`): `first` whose
  alternatives are tagged by the callee they are for (`| "Warn" => (wp_apply hWarn …)`); when the
  next redex is a call, the alternatives tagged with another callee are skipped. The rafthttp proofs'
  log macros (`zap_log`, `dl_dropped`, `send_drop`, ...) were `repeat' (first | wp_apply spec₁ … |
  … | wp_auto)`; their last round, where every spec fails, was 75% of a `zap_log`. The 16 rafthttp
  modules: 1402s -> 1000s (decodeLoop 282 -> 184, snapshotHandler.ServeHTTP 216 -> 138);
  `RaftCluster.AddMember` 45s -> 27s.
- **`indexer.updateElem`**: the loop body's two `if obj != nil` joined (`wp_join`) at the slice
  each fills, so the index lookup and the add/delete loops run on two goals, not eight: 100s -> 31s.

Tried and dropped: `first_callee` looking past pure redexes (a speculative `wp_pures` to find the
callee when the next redex is no call) cost what it saved. Found, not changed: the k8sdaemonset
`Server.{remove,create,update,watch}` prove their 770-line body twice, once per key form
(`mkKey "" name`, `mkKey ns name`), joinable at the `if t.namespaced` (~45s each);
`Reflector.list`'s page-size `if` chain (~18s); `Refinement`'s `lcm_mono`/`rd_mono` `first`
searches (23s of failed `simp_all`); `wp_auto_lc` (~1s a call, `SnapApplyWalk`'s 52 calls 101s)
stays Perennial's. A profile's backtracked time (failed tactics under a succeeding parent, the
`trace.profiler` output at a 100ms threshold) finds such searches: over the 62 other modules above
40s, more than 10s only in these, `checkIntervals` (10s) and rafthttp modules changed here.

## Build performance (2026-10-24, Perennial `9f296e8cc`: `wp_auto`'s simp by `Lean.Meta.Sym`)

Perennial `9f296e8cc` simplifies WP expressions (`gooseExprSimp`, the simp call of `wp_auto`) with
`Lean.Meta.Sym.simp` instead of `Meta.simp`, set up to give the same result: the same lemmas and
unfoldings, the user simprocs, the `@[congr]` lemmas with binder hypotheses, and a proof exactly
where `Meta.simp` has one (`goose.wp.symSimp`, on by default; `false` returns to `Meta.simp`).
`set_option goose.wp.symSimpCheck true` runs both and fails where they differ (but in a `Decidable`
instance argument); with it the whole repository builds, so no proof here changed. Full timed builds,
CPU per module, `Meta.simp` -> `Sym.simp`: `node.run` 79s -> 53s, `raftNode.start` 102s -> 76s,
`watchGRPCStream.serveSubstream` 90s -> 73s, `serverWatchStream.sendLoop` 215s -> 191s, the witness
`stepLeader/Rest` 210s -> 179s, the 30 modules over 60s 3009s -> 2788s; the whole build's CPU about
the same (8h28m vs 8h38m, the `Sym` build on a busier machine, where modules that never call
`wp_auto` were 4-5% slower too): most of `wp_auto`'s time is not in its simp.

## Build performance (2026-10-24, branch `perf/2026-10-23`)

On the Perennial `ef0f3eef4` pin (native-compiled tactics). Profiling with `trace.profiler` must load
`PerennialMeta`'s shared library as the build does (`lean --setup .lake/build/ir/<module>.setup.json`):
a plain `lake env lean` interprets the tactics and overstates their cost. The fingerprint of every
root statement, the definitions they reach and the axioms is the same; `etc/tcb-report.py --check`
and every collection pass. Cold builds of the repository's 6393 modules: CPU 7.71h -> 7.69h (the
untouched modules' noise is as large as the gains), wall 21m01s on the branch. Each change, the
module alone, base vs branch:

- **`iframe #` by name** (`watchGRPCStream.run`, `NewServer`, `EtcdServer.{start,Txn,run}`,
  `unaryClientInterceptor`): `iframe #` runs a `Frame` search for every persistent hypothesis (about
  130 in `NewServer`), 0.5-1s a call; each site now names those it framed (a throwaway probe framed
  them one by one and kept a site only if the goals came out identical). `watchGRPCStream.run` (on
  the critical path) 172s -> 145s, `NewServer` 141s -> 120s, the others 4-9%.
- **`raftLog.append`**: three `repeat' split; all_goals omega` ran over the truncated log's
  `toNat`-laden length facts; cleared there: 33s -> 19s.
- **`btree node.iterate`**, **`moveVictims`**: `simp_all` over a large context replaced by a simp of
  the one fact: 32s -> 22s, 24s -> 17s.
- **`StepGhost`**: `iframe % # ∗` -> `iframe # ∗ <;> iframe %`: 21s -> 18s.

Tried and dropped: `iframe #` by name in `EtcdServer.Range`, `serverWatchStream.{recvLoop,sendLoop}`,
`VerdictLemmas`, `ReadLemmas`, `newApplierV3Backend`, `lessor.recvKeepAliveLoop` (within noise),
client `Results` (the probe's names broke it); `simp only` for `rw [decide_eq_* _]` on a WP goal
(`raft.restore`, 3%). Found, not changed: `wp_auto_lc` is the largest single cost everywhere
(0.4-0.6s a call, Perennial); `iframe #` itself could skip hypotheses whose head symbol matches no
conjunct (a proposal for iris-lean/Perennial); the 6197 modules under 5s are 44% of the CPU, mostly
importing.

## Perennial pin `6b58510f9`: method sets (2026-10-27, branch `perennial-method-sets`)

The pin moved from `f73703285` to Perennial `6b58510f9` (10 commits): goose emits every named
type's method sets (`8ef540a62`: `T.TypeAssumptions.method_set`/`ptr_method_set`, `go.MethodSetIs`,
`go_type_set`), writes an interface type as all its methods, and names an unexported method by its
package-qualified id. Not `lean`'s head `7e1ddf896`: that merges uniform function results
(`2b17d5f09`), which changes every translated function's body and so about 2700 proofs here;
`6b58510f9` is the last `lean` head before it (`notes/decisions.md`, "Method-set facts are theorems
of goose's method sets"). `etc/goose.py` regenerated 169 files (`client/v3` and `etcdserverpb` are
now chunked: the method sets make them larger).

**The method-set premises are discharged.** Each is now proved from the package assumptions the
results already take:

- the classes `ErrorStringLeaf`, `ErrorStringNoGRPCStatus`, `RpctypesEtcdErrorMethods`
  (`etc/gen-init.py`), `ErrorStringNotWriter`, `PeerPausable`, `v3rpc.QuotaKVServerIsKVServer`,
  `v3rpc.ServerMethodSets` get instances (`*_inst`); no statement takes them as binders;
- Perennial's `context.ErrorStringIsError`/`DeadlineExceededIsError` are gone (theorems there);
- the closed theorems lose the explicit premises `Hms : v3rpc.ServerMethodSets`, `hAs :
  errors.AsTarget rpctypes.EtcdError.ty` (`rpctypesEtcdError_asTarget`) and k8setcd3's `hse :
  storageErrTyOk`, `Hty : objTyOk` (`objTyOk_holds`, `storageErrTyOk_holds`); the specs below the
  adequacy theorems (`Main.spec`, `partitioner.spec`, ...) keep them, discharged there.

Left: `ContextReadErrs` and `ContextErrsClient`, which need the values of `context.Canceled` and
`DeadlineExceeded`, not only their method sets (`notes/perennial-changes.md`, "Context:
`Canceled`'s message cell"). Other fixes: `testEmbeddedIface` names its method
`go.etcd.io/etcd/api/v3/etcdserverpb.testEmbeddedByValue` (the six `Register*Server` proofs);
bbolt `errors`' initializer takes `errors.Assumptions` (its own do not import `errors`).

Trust base unchanged (724 axioms, 4 `sorry`s, `etc/tcb-report.py --check`; every collection
passes). Full build: 9409 jobs. `etc/goose.py --check` and `etc/gen-init.py --check` pass; the raft
interface regenerated (`os_isPkgInit_Stderr` lost the `context` premises).

## Perennial pin `f73703285` (2026-10-26, branch `worktree-perennial-bump`)

The pin moved from `24bef275e` to Perennial `lean` `f73703285` (66 commits), for its GooseLang
extensions and its crash and distributed adequacy theorems. What changed for this repository:

- **Extensions in place of the FFI** (`4ce1bd4da`): the binders `[ext : FfiSyntax] [ffi : FfiModel]
  [FfiInterp ffi] [FfiSemantics ext ffi]` are `[GooseExts] [GooseSemantics] [GooseInterp]` (about
  6650 files, by script; `etc/gen-init.py`, `etc/gen-link.py`, `etc/gen-btree-link.py` and
  `etc/verified-code.py` emit or read the new form). The disk FFI is gone (`7b607280f`): the
  examples' closed theorems close the list as `[trivialExt]` (`examples/lib/etcdstart/TrivialExt.lean`: no
  operations, no state, no ghost state), a stand-in until they use a real extension. The
  trust-boundary axiom `goose_adequacy_start` (`Proof/runtime/Start.lean`) is restated over the new
  `goose_adequacy` (`extsInitgP`/`extsInitP`, `extsGlobalStart`/`extsLocalStart`, `σ.threads`).
  With extensions, the D19d alternative to it (an extension whose start resources are the
  registry's and the network's rights) is now buildable.
- **The thread count is local** (`54581c561`): `Proof/runtime/Threads.lean` at `ρ.2.1.threads`;
  `GooseLocalGS` has two more fields (thread and crash ghost state), `heapWith` a structure update.
- **Maps compare keys with `==`** (`293bcbdd8`): `SafeMapKey` is restated (`key_ok`, and the
  comparison with any key): `LeaseItem`'s and `Revision`'s instances re-proved (`revision_decEq` moved
  to `mvcc/Defs.lean`), `safeMapKey_ptrErr` from Perennial's `safeMapKey_interface_pointer`;
  `ownMapDef` is `∃ mv ps, ... ∗ ⌜map.Repr m mv ps⌝`: raft's `progress_map_agree` from Perennial's
  new `ownMap_agree`, `backend/ReadLemmas.lean`'s split/combine/valid ported.
- **A struct load through nil panics** (`8b29d8cb6`): Perennial's `BigEndian` specs take
  `isPkgInit pkg_id.encoding.binary`, so do `binary.bigEndian.{Uint64,PutUint64}.spec` (their
  callers already had it); `bigEndian_ne_null` (`Proof/encoding/binary/Defs.lean`) for the rafthttp
  proofs that load the global.
- **Float `==` is IEEE** (`08d191151`): the uninterpreted `float64Eq`; `Client.dialSetupOpts` and
  `Transport.Start` case on it.
- **Blank struct fields** are `«_#i'»` (`48b95c270`): four literals of `sync.atomic` and `RWMutex`.
- `Protocol/Ghost.lean` names its `[ext : GooseExts]` where it uses the instance.

No top-level result changed (but the two `bigEndian` specs' preconditions); trust base unchanged
(722 axioms, 6 `sorry`s, `etc/tcb-report.py --check`). Full build: 9324 jobs.

## Perennial pin `ef0f3eef4` (2026-10-24)

The pin moved from `c25bef57e` to Perennial `lean` `ef0f3eef4`, which brings its own build-speed
changes: the proof automation compiled to native code (the `PerennialMeta` library), the
`needsGooseSimp`/`PureWp` caches kept for a whole declaration, `solve_typed_pointsto_agree` building
a direct proof term, and in the translator, every generated definition `noncomputable` with no
linters in generated files and a large package's translation split into chunk modules
(`Code/go_etcd_io/etcd/api/v3/etcdserverpb/chunk*.lean`). The translations are regenerated
(`etc/goose.py`, 362 files); no proof needed a change. Trust base unchanged (615 axioms, 4
`sorry`s; every collection passes). A cold full build (`LAKE_ARTIFACT_CACHE=false`, 32 cores,
Perennial's included): wall 23m38s, CPU 8h25m, the longest import chain 12m28s.

## Build performance (2026-10-22, branch `perf/2026-10-22`, merged into `lean`)

Cold full builds (`LAKE_ARTIFACT_CACHE=false`, 24 cores shared with other jobs) of the base `c3dc7114e7`
and of the branch: wall 47m07s -> 37m33s, CPU 10h08m -> 9h28m, the longest import chain 23m23s ->
18m51s; most of that is the machine's load (the 5828 modules the branch does not touch: 33003s ->
31550s CPU). The 66 modules it touches: 3515s -> 2573s CPU. The fingerprint of every root statement,
the definitions they reach and the axioms is the same; `etc/tcb-report.py --check` and every
collection pass. What changed, each commit with its measurements:

- **`kv/deliverable`'s getter dispatch**: its `wp_getter` tried four getter specs in turn inside a
  `repeat` over 80 cases; it now reads the method off the next redex (`raft__Step/Dispatch.lean`):
  180s -> 45s.
- **`w32_ne`/`nonsnap` decide** (`raft__Step/Base.lean`): both close a goal of message-type literals
  with `word`, whose `word_unfold_lit` is `simp ... at *` and so rewrites every hypothesis (a step
  result's: 11s a `nonsnap`); `of_decide_eq_true rfl` first. The 49 raft__Step modules 1214s -> 984s.
- **The unused-variables linter off** for `NewServer` (31s of linting; on the critical path),
  `watchGRPCStream.run` (19s; also turned off on `lean` meanwhile, the merge keeps one), `raftNode.start` (8s), `serveSubstream` (7s).
- **`solve_pkg_init` memoized** (`Proof/github_com/mit_pdos/etcd_grove/PkgInitMemo.lean`, an
  `elab_rules` override for its importers): Perennial's search walks the package-dependency tree of
  each `isPkgInit` hypothesis without remembering failed packages, about 10s a call where the context
  holds a main package's (the examples' `Main`s, `v3rpc/Server`, `EtcdServer.Range`/`Txn`/
  `applyEntryNormal`): `linkv3/Main` 69s -> 23s, `v3rpc/Server` 58s -> 36s, `Txn` 90s -> 75s. The
  general fix is Perennial's (memoize `pkgInitChain`), not yet proposed there.
- **`stepLeader/Rest` in sequence** (`set_option Elab.async false`): its eight theorems took 384s CPU
  in parallel, 156s in sequence (presumably the WP tactics' per-thread caches); 424s -> 177s in the
  cold builds.

Tried and dropped: Perennial's `goose.wp.letRun` (1, 4, 8), `goose.wp.introSimp false`,
`goose.iframe.prepass false` on the costliest WP proofs (within noise, or proofs break); the
`PkgInitMemo` import in `NewServer`, `watchGRPCStream.run`, `dispatch`, `sendLoop` and six others
(no gain: their contexts hold no deep `isPkgInit`); `Elab.async false` for `Refinement`,
`InvRaftPhys`, `MsgRest` (10-15% less CPU, more wall). Found, not changed: the `RaftWitness` copies of
`stepLeader/Rest` (401s), `kvwitness/deliverable` (165s) and `Base`'s macros have the same costs (the
part is outside `Proof/`); `word` everywhere simplifies the whole context (a goal-only mode in
Perennial would help every WP proof); the long WP proofs (`NewServer`, `watchGRPCStream.run`,
`sendLoop`) spend their time over hundreds of 1-10s steps on large function bodies, with no single
hot spot.

## Build performance (2026-10-20, branch `perf/2026-10-20`)

Cold full build of the branch at its base `20f336b31a` (`LAKE_ARTIFACT_CACHE=false`: without it Lake restores every module from the
toolchain's artifact cache and compiles nothing), 24 cores shared with other jobs: wall 1h03m ->
28m47s, CPU 8h53m -> 6h58m, the longest import chain 47m03s -> 17m19s; the fingerprint of every
root statement, the definitions they reach and the axioms is the same, and `etc/tcb-report.py
--check` passes. What changed, each commit with its measurements:

- **Getter dispatch** (`raft__Step/Dispatch.lean`): `Step`'s `wp_get`/`wp_gets`/`wp_drive`
  (`ElectionLemmas.lean`, `ReplLemmas.lean`) and `raft.send`'s `getters` tried each getter spec
  (and field load) in turn, and a failing `wp_apply` costs ~0.5s on `Step`'s body (`wp_pures`
  twice); they now read the method or field off the next redex and apply that spec only. The 46
  raft__Step modules: 5223s -> 1250s CPU; `raft.send` 290s -> 51s.
- **Joins** (`wp_join`) where a case split was followed by `all_goals <the rest of the
  function>`: `Step`'s lease check (`wp_lease_check`: MsgVote_gt 911s -> 63s with the dispatch),
  the stale-term `(checkQuorum || preVote) && ...` test in ten branch files, stepLeader's switches,
  `Txn`'s serialize tail and its ten returns' deferred closure, `Range`, `processInternalRaft
  RequestOnce`, `closeSubstream` (the removal verified 15 times), `updateLeadership`, the watch
  streams' send-error tests.
- **A loop sees only what it reads**: `wp_for` generalizes the whole spatial context into the
  invariant and `wp_for_post` reframes it each iteration; `NewServer`'s two transport loops ran
  over 200 hypotheses (460s of ~740s; since the merge with `lean` the first loop's body is dead,
  no remotes at bootstrap, and only the second is joined). `wp_join at (App (App (App (Val doFor) _) _) _) with [...]`
  gives the loop its hypotheses only: 798s -> 335s.
- **A later out of sight**: a `□ ▷ P` hypothesis makes `wp_auto`/`wp_apply` search every
  hypothesis for a later to strip (`IntoLaterN`) at every step; `unaryClientInterceptor` holds it
  as a private `laterHid` inside its proof: 91s -> 39s.

Found, not changed: `solve_pkg_init` (Perennial `Pkg.lean`) walks every `isPkgInit` hypothesis's
dependency tree without memoization at each `wp_apply` (~10s over 42 calls in `Range`); 51
`iframe #` over ~130 persistent hypotheses in `NewServer`; `kv/deliverable`'s 80 eager case splits
(a lazy split stalls on getter calls `wp_getter`'s `+noauto` cannot reach). Tried and dropped:
joins in `uberApplier.dispatch` (3-8%), `raftNode.start` (1.5%), the unused-variables linter off
in `recvLoop` (none). The 3570 modules under 5s are 157 min of the CPU, mostly importing.

## `word`'s shared cache: heartbeat timeouts that depend on scheduling (2026-10-21, branch `raft-retarget`)

Under a parallel full build, `raft__Step/MsgStorageAppendResp.lean:497` (in
`wp_Step_MsgStorageAppendResp_snap`, S-d3b) once ran out of its 1000000 heartbeats, and passed when
built alone, on the same tree. Cause: `word`'s caches (`Perennial/Std/Word/Cache.lean`:
`wordCache` and `failCache`, process-global `IO.Ref`s) are shared between the declarations Lean
elaborates in parallel within one module, so whether a `word` call hits the cache, and hence the
heartbeats a proof uses, depends on which declaration ran first: a proof near its limit fails on
some runs only. The same class as the flaky `stepLeader.lean` build (`notes/flaky-stepleader-build.md`,
fixed in Perennial `fb1ecb030`, "no global mutable state shared between parallel declarations").
Worked around locally: that theorem's limit raised to 4000000 (what is proved is unchanged). To
propose to Perennial as its own change: the caches keyed per declaration (or held in the tactic's
own state), so that elaboration is deterministic. Other proofs near their limits may show the same.

# Planned

## Kubernetes' etcd3 storage backend: planned (2026-10-22)

`notes/k8s-etcd3-plan.md`: generic logically atomic specs of `k8s.io/apiserver/pkg/storage/etcd3`'s
`*store` methods against a Lean copy of Kubernetes' `correctness.Model`, for any codec meeting a
contract (encoding not canonical), then a closed driver theorem (`TestCorrectness`'s traffic and
porcupine check over in-process etcd, a simple non-canonical codec; a failed write ends a run
unchecked at first). Needs from the client proof: `Range`'s error identity (`ErrFutureRev`,
`ErrCompacted`). Translation survey: branch `k8s-etcd3-goose`. Nothing proved yet.

## bbolt: every public triple proved and linked (2026-11-05, branch `worktree-bbolt-v2`)

Every frozen public triple of bbolt (the one-function specs `Spec/go_etcd_io/bbolt/<T>__<M>.lean`,
over `Api.lean`'s sealed predicates and laws: `Open`, `Close`, `Begin`,
`Commit`, `Rollback`, `Tx.Bucket`, `CreateBucket(IfNotExists)`, `DeleteBucket`, `Bucket.Get`, `Put`,
`Delete`, `Cursor`, the cursor's `First`/`Last`/`Next`/`Seek`/`Prev`, `Info`, `Stats`) is proved, with no `sorry` in `Proof/go_etcd_io/bbolt` or
`Spec/go_etcd_io/bbolt`, and linked: `Proof/go_etcd_io/bbolt/Link.lean` (`etc/gen-link.py --bbolt`,
callees read off the proofs' binders, `etc/link_bbolt.py`), `Results.lean` (`#print axioms` of the
24 public results; the backend's 20 `_kv` specs are not among them, being still the backend's
axioms until the backend switch), trust collection `etc/tcb-collections/bbolt.txt`. The public results still
take two hypotheses (`Link.lean`'s section `links_pending`):

- `fs.FileMode.String.spec` (`Open` logs the mode with `%s`): provable once `FileMode.String` is
  translated (`Code/io/fs.toml`, project `bboltfs`; the proof sketched in
  `notes/bbolt-proof-plan.md`, "Item 7"); deferred to the merge into `lean`, whose regeneration
  rebuilds the tree anyway (the user's choice).
- `PidSetDeleteUnfold` (`delete` on the named map type `pidSet`): Perennial's fix landed on its
  `lean` (`542338360`, `delete_map` at any `t ↓u go.MapType ..`, the user's sign-off); this branch's
  pin `c6d352196` predates it, so it goes with the Perennial catch-up at the merge
  (`wp_mapDelete_underlying` replaces it).

New trust since the API spec, all user-approved: `strings.ToLower` (returns some string),
`sort.SliceIsSorted` and `reflect.DeepEqual` at `map[Pgid]struct{}` (reflection; trust-boundary
axioms `Proof/{strings/ToLower,sort/SliceIsSorted,reflect/DeepEqual}.lean`,
`notes/perennial-changes.md`), and `fmt.Errorf`'s post with `IsPointerError`. Spec decisions made
while proving (D-H to D-M) are in `notes/bbolt-spec-decisions.md`; where the proof stands and what
is left, `notes/bbolt-coordinator-handoff.md`. Next: the concurrent bbolt test over those spec files, the
backend switch (etcd's backend off the `_kv` axioms), the merge into `lean` with the Perennial
catch-up.

## bbolt v2: translated with bodies (2026-11-03, branch `worktree-bbolt-v2`)

bbolt's four packages are translated with bodies by project `bbolt` (`etc/goose.py`, the fork's
`goose-lean`), over Perennial's byte memory and this repository's `os`/`syscall`/`unix` (osFsExt's
models), to which every project moved (bbolt's `os.FileMode` fields cannot be named under Perennial's
names-only `os`). Package initialization is generated for them and for `os`. No bbolt proof yet: the
backend still rests on the 20 bbolt axioms. What is translated, the models of every call bbolt makes,
and what of `old/bbolt/` carries over: `notes/bbolt-v2-infra.md`.

**The proof's foundation (U0a, 2026-11-03).** The invariant design's models and resource predicates
exist as definitions (`Proof/go_etcd_io/bbolt/Model/`, `Inv/`), every shared lemma a `sorry`'d
statement (102, by module and unit in `notes/bbolt-proof-plan.md`), and `Api.lean`'s predicates are
sealed over them (`@[no_expose]` defs; the laws proved from their `…Def` versions; the statements
unchanged, their ambient instance arguments grown by the heap's). The plan of record, with U0a's
deviations from the design: `notes/bbolt-proof-plan.md`.

**The internal specs (U0b, 2026-11-03).** Every internal function spec one work unit uses and
another proves is stated, one file per function (`Spec/go_etcd_io/bbolt/<T>__<M>.lean`,
`…/internal/{common,freelist}/…`), each with a `sorry` stub: `internal/common`'s 81, the freelist
interface's 14 and `newFreelist`, and 57 of the main package (page access, the node layer, the
writer's search and materialization, frees, rebalance, spill, dereference, allocation, the
readers' read path, the lifecycle, the internal `Begin`/`Commit`). They are over the contexts of
`Inv/Ctx.lean` (`wtxW`: the writer's working state; `wdbW`: its database side; `rdTxK`: a reader
with its view) and the relations of `Model/WOps.lean`. Per unit, what it proves and may assume:
`notes/bbolt-proof-plan.md`, "U0b". The open-time specs wait for the fork commit `fork-open.diff`.
Next: wave 1 (U1, U2, U3, U6).

## The old bbolt proofs, kept for the redo (2026-10-30)

Branch `bbolt` (bbolt v1.5.0's read path, the writer, buckets, puts and deletes, the freelist and
`internal/common`, sequential use; 2026-10-10 to 10-19, against `lean` `67c6b92` and Perennial's
`goose-bbolt`) is merged with its history, its specs and proofs moved to `old/bbolt/` under their
own paths (`old/bbolt/README.md`), outside every build glob and script root: broken against the
current tree, kept for reference while bbolt is re-proved. The branch's state is its
`notes/STATUS.md` section, `old/bbolt/notes/STATUS-bbolt.md`; the plan,
`old/bbolt/notes/bbolt-proof-plan.md`. The spill proof left uncommitted in its worktree is in
too (`cd1bf36f2e`, unchecked). Re-proving a file means bringing it back under `Spec/`/`Proof/`
against `lean`'s bbolt translation and axioms (`Proof/go_etcd_io/bbolt/`, the backend's boundary).

# Index

## Sections moved to status-history.md

Every heading of this file that moved to `notes/status-history.md` (2026-10-22, the restructuring),
in the file's order (mostly newest first): a reference `notes/STATUS.md, "..."` to one of them
resolves there.

- Theorem A's open laws (`etcdBootCOff_holds`, `Proof/.../dist/crash/EtcdBootCOff.lean`)
- #92 stage 1: theorem A closed over the real member, X04's holes named (2026-12-12, branch `z4-land-prep/2026-12-12`)
- Durability stage II (p): the restart path (2026-11-02, branch `worktree-agent-raftrestart`)
- Durability stage II (s): kvdurable merged, its stand-ins replaced (2026-11-02, branch `worktree-kvdurable`)
- `lean` merged into the DaemonSet branch: three Perennial pins, and a Goose blocker (2026-10-28, branch `k8s-daemonset-proof`)
- Raft's node API for etcd's server, drafted (2026-10-27, branch `server-port`)
- D22 receiver epochs, S1-S4: the store's fields lock-held; S5 designed (2026-10-22, branch `worktree-agent-ac204083d5bd27672`)
- Witness support, W3b-A: the raft predicates with a witness (2026-10-20, branch `raft-witness`, in progress)
- Witness support, W5: the witness across reconfiguration (2026-10-20, branch `raft-witness-w5`)
- Witness support, W3b: `Process`, at W2's ghost state, and the `Witness` interface (2026-10-20, branch `raft-witness-w3b`)
- Witness support, W3a: the tracker's epoch and `witness.go` specified with a witness (2026-10-20, branch `raft-witness`)
- Witness support, W2: the protocol with a witness (2026-10-20, branch `raft-witness-w2`)
- Witness support, W1: the build green on witness-free configurations (2026-10-20, branch `raft-witness`)
- watch-resume: the watch client's reconnection (2026-10-20, branch `watch-resume`; done)
- Partitions, S3b: `Main` and the closed theorem `etcd_partition_safe` (2026-10-20, branch `linkv3p`, worktree `/shared/etcd-grove-pt`)
- Partitions, S3a: the example's functions proved (2026-10-20, branch `linkv3p`, worktree `/shared/etcd-grove-pt`)
- Partitions, S1/S2: the partition hooks' axioms and proofs (2026-10-20, branch `linkv3p`, worktree `/shared/etcd-grove-pt`)
- Partitions, S0: `examples/etcd/partition`, its test and translation (2026-10-20, branch `linkv3p`)
- Plan: network partitions, `linkv3p` (2026-10-20, planned; nothing started)
- linkv-txn stage F: `Apply` (2026-10-20, branch `linkv-txn-f`)
- linkv-txn stage E: the Go model's proofs (2026-10-20, branch `linkv-txn-e`)
- linkv-txn stage D: the Go program `examples/etcd/txnlin` (2026-10-20, branch `linkv-txn-d`)
- linkv-txn stage C: the robustness model and its relation to etcd's state (2026-10-20, branch `linkv-txn-c`)
- linkv-txn stage B1: a delivered writing Txn ran its ranges (2026-10-20, branch `linkv-txn-b`)
- linkv-txn stage B2, B3: read-only Txn's read update; the replies' values (2026-10-20, branch `linkv-txn-b`)
- linkv-txn stage A: at-most-once Delete and Txn (2026-10-20, branch `linkv-txn`)
- Plan: linkv over Delete and Txn (2026-10-20, stage A done, see above)
- D22 S-f carried out: the backend boundary (2026-10-19)
- D22 S-b: the merged snapshot's content, `!found`, the term's witness (2026-10-19, branch off `raft-retarget`)
- D22 S-i carried out: the snapshot stream in the network contract (2026-10-20)
- D22 S-g carried out: `restore` with data; `Restore` stopped on the store's fixed fields (2026-10-19)
- D22 S-b′ designed: the certificate on the message (2026-10-20)
- D22 S-c carried out: `MsgSnap` at `RawNode.Step` (2026-10-20)
- D22 S-h carried out: the merged snapshot's sender (2026-10-20)
- D22 S-j2 stopped: the receiver's `applySnapshot` needs the store's epochs first (2026-10-20)
- D22 S-b′ part 1 carried out, the rest designed (2026-10-20)
- D22 S-d designed: a pending snapshot through `Ready`/`Advance` (2026-10-20)
- D22 D22l carried out: the term witness over later batches (2026-10-20)
- D22 S-b′2 carried out: the storage's certificate registry (2026-10-20)
- D22 S-b′3 carried out: the snapshot's certificate on the network message (2026-10-20)
- D22 S-b′4 carried out (2026-10-20, branch `raft-retarget`)
- D22 S-d1 part 1 carried out (2026-10-20, branch `raft-retarget`)
- D22 S-d1b carried out (2026-10-21, branch `raft-retarget`)
- D22 S-d2 carried out (2026-10-21, branch `raft-retarget`)
- D22 S-d3 designed precisely, stopped (2026-10-21, branch `raft-retarget`)
- D22 S-d3a carried out (2026-10-21, branch `raft-retarget`)
- D22 S-d3b carried out (2026-10-21, branch `raft-retarget`)
- D22 S-d4 designed precisely, stopped after S-d3b (2026-10-21, branch `raft-retarget`)
- D22 S-d4 carried out (2026-10-21, branch `raft-retarget`)
- D22 S-d4 items 3-4 carried out (2026-10-21, branch `raft-retarget`)
- D22 S-r carried out: the Go change made and tested (side branch), the proof designed (2026-10-21, branch `raft-retarget`)
- D22g and D22k carried out (2026-10-19, branch `raft-retarget`)
- D22 S-a: the no-transfer mode split (2026-10-19, branch `raft-retarget`)
- D22 S-0: the plan checked (2026-10-19, branch `raft-retarget`)
- D22: T-S scoped, the snapshot path (2026-10-19, branch `raft-retarget`)
- `lean`'s key-value store merged into `raft-retarget` (2026-10-19)
- D20: linkv3, the three-member instance (2026-10-19, branch `linkv3`)
- D20 (c): linked, initialized, closed (2026-10-19, branch `linkv-apply`)
- D20 (c): `Check` and `Main` (2026-10-19, branch `linkv-apply`)
- D20 (c): `Apply` (2026-10-19, branch `linkv-apply`)
- D21 M5: putget3 and `etcd_putget3_safe` (2026-10-19, branch `raft-retarget`)
- D21 M6: at-most-once firing of a client write (2026-10-19, branch `raft-retarget`)
- D21 M2: the network contract and `Process` (2026-10-19, branch `raft-retarget`)
- D21 M2r: the sender's promise and transfers off (2026-10-19, branch `raft-retarget`)
- D21 M3: no `MsgSnap` without compaction (2026-10-19, branch `raft-retarget`)
- D21 M4: the cluster's resources split (2026-10-19, branch `raft-retarget`)
- D21 M2: the network contract designed; stopped (2026-10-19, branch `raft-retarget`)
- D21 M1: the sender's message bundle (2026-10-19, branch `raft-retarget`)
- D21 M0: the no-`MsgSnap` argument (2026-10-19, branch `raft-retarget`)
- Item 9, stage 3: the closed theorem (D19r carried out) (2026-10-18, branch `raft-retarget`)
- Item 9, stage 2: `Main` proved; stage 3 stopped (D19r) (2026-10-18, branch `raft-retarget`)
- D20: the linearizability instance's local pieces (2026-10-19, branch `slice-wk`)
- The lessor's keep-alives aligned: the invariant checks `closeRequireLeader`'s fix (2026-10-18, branch `slice-wk`)
- The etcd pin 8a24be2a3: `closeRequireLeader` and the retry interceptor (2026-10-18, branch `slice-wk`)
- D19q: the server's workload parameter (2026-10-18, branch `raft-retarget`)
- The client lease, stage (c): the gRPC half (2026-10-18, branch `slice-wk`)
- The client lease: done, stages (a), (b), (d) (2026-10-18, branch `lease-client`)
- The client lease: survey, stopped for decisions (2026-10-18, branch `lease-client`)
- D19i part 1 carried out: the floor published at `advancec`; `snapshot`/`compactRaftLog` restated (2026-10-18, branch `d19i1-raft`)
- D19l (v), D19m `store.Close`: `restore`'s premise, the store's stop token (2026-10-18, branch `raft-retarget`)
- D19l (iii): the prometheus label specs restated, per-vector label facts (2026-10-18, branch `raft-retarget`)
- D19l (i), (ii): the ticker-reset and `AuthInfoFromTLS` fixes in the fork (2026-10-18, branch `raft-retarget`)
- D19j carried out: `watch.go`'s package facts from `v3rpc`'s, `io.EOF` stays (2026-10-18, branch `raft-retarget`)
- Audit B4b: latent axioms and premise gaps; ten stopped (D19l) (2026-10-18, branch `raft-retarget`)
- Audit B4a: four false etcd-internal axioms restated, four stopped (D19m) (2026-10-18, branch `raft-retarget`)
- `raftRequestAlarm`: D19k, stopped then carried out (2026-10-18, branch `raft-retarget`)
- D19i part 2: the backend's dedupe fix in the fork; `monitorStorageVersion` restated (2026-10-18, branch `raft-retarget`)
- `localKept` from the cluster's invariant; `watchVars` stopped (D19j) (2026-10-18, branch `raft-retarget`)
- D19i part 1: stopped, needs a decision (2026-10-18, branch `raft-retarget`)
- Audit B2: stopped, needs a decision (D19i) (2026-10-18, branch `raft-retarget`)
- Audit B1: no axiom over every semantics (2026-10-18, branch `raft-retarget`)
- Audit B3: `applyConfChange` restricted; the quota under `backendUnderQuota` (2026-10-18, branch `raft-retarget`)
- D19b: mvcc compaction's `CompactSmall` from receipts (2026-10-18, branch `raft-retarget`)
- D19c's move: the size clauses at execution, `clusterLogBound` gone (2026-10-18, branch `raft-retarget`)
- D17d: `rnSnapOnce` proved (2026-10-18, branch `raft-retarget`)
- D19b stage 5: `rnLogFits` from receipts (2026-10-18, branch `raft-retarget`)
- D19b stage 5: `rnLogFits` stopped (2026-10-18, branch `raft-retarget`; superseded the same day, see above)
- D19g carried out: `NewServer.spec` meets the allocation and serving (2026-10-18, branch `raft-retarget`)
- Item 9, point 7: `Main`'s local pieces (2026-10-18, branch `raft-retarget`)
- Proof/Lib: the package-independent facts (2026-10-18, branch `proof-lib`)
- D19d and D19e: program start's rights, once (2026-10-18, branch `raft-retarget`)
- D19c: option (a), the workload clause proved but its size bound (2026-10-18, branch `raft-retarget`)
- D19c: unit N3 stopped (2026-10-18, branch `raft-retarget`)
- D19b: the lifetime bounds from time receipts (2026-10-18, branch `raft-retarget`)
- Item 9: the adequacy example (stage 1; stopped) (2026-10-18, branch `raft-retarget`)
- D18: the client's Put-then-Get from the persistent updates (2026-10-17, branch `raft-retarget`; adopted 2026-10-18: the monotone route for the example, the prophecy deferred)
- D15: `CheckQuorum` and `PreVote` off by a patched `bootstrap` (2026-10-17, branch `raft-retarget`; temporary, reverted the same day)
- D17: srvBuildGap's rows (2026-10-17, branch `raft-retarget`)
- Raft: CheckQuorum and PreVote on (2026-10-17, branch `raft-checkquorum`)
- D14i: the uber-applier's rows built (2026-10-17, branch `raft-retarget`)
- Integration: `construct` and `lean` into `raft-retarget` (2026-10-17, branch `raft-retarget`)
- Server construction, unit N4: `NewServer` proved (2026-10-17, branch `raft-retarget`)
- Server construction, unit N4, D14g and the constructors (2026-10-17, branch `raft-retarget`)
- Server construction, unit N4, continued: the write budget threaded; stopped at the server's write-back budget (2026-10-17, branch `raft-retarget`)
- Server construction, unit N4: the KV over both stores, the hook installed late; stopped at the constructors' contracts (2026-10-17, branch `raft-retarget`)
- Server construction, unit N1: stopped at `NewServer`'s proof (2026-10-17, branch `raft-retarget`)
- Server construction, stage N0: `NewServer`'s interface (2026-10-16, branch `raft-retarget`)
- Server construction, unit N2: the allocations and the residual (2026-10-17, branch `raft-retarget`)
- Item 4: server start and gRPC (branch `construct`)
- Item 5: client construction (branch `construct`)
- Item 6: the backend's construction and the files (branch `construct`)
- Item 8: package initialization (branch `construct`)
- Special cases derived (2026-10-18, branch `derive-pairs`)
- Proof families as lemmas (2026-10-17, branch `proof-families`)
- Repeated in-proof blocks as macros (2026-10-17, branch `proof-macros`)
- Copied helper lemmas merged (2026-10-17, branch `helper-moves`)
- Dead code removed (2026-10-17, branch `dead-specS`)
- Retargeting raft to v3.7, stage R8b: the new cluster's start, `StartNode` and the server's raft wrapper (2026-10-16, branch `raft-retarget`)
- The compaction premise `NoDelPutAt` is not met by the gRPC checks (2026-10-14)
- Retargeting raft to v3.7, stage R8a: the bare `MemoryStorage` without a snapshot is a `Storage` (2026-10-16, branch `raft-retarget`)
- Retargeting raft to v3.7, stage R7c: the errors named, two premises retired (2026-10-16, branch `raft-retarget`)
- Retargeting raft to v3.7, stage R7b: the server's raft contracts are theorems (2026-10-16, branch `raft-retarget`)
- Retargeting raft to v3.7, stage R7a: raft's side of the server's contract (2026-10-16, branch `raft-retarget`)
- Retargeting raft to v3.7, stage R6: the swap, the server and the register over the one raft tree (2026-10-16, branch `raft-retarget`)
- Retargeting raft to v3.7, stage R5: the node layer over pointer messages (2026-10-16, branch `raft-retarget`)
- Retargeting raft to v3.7, stage R4: raft.go over pointer messages (2026-10-16, branch `raft-retarget`)
- Retargeting raft to v3.7, stages R2 and R3: confchange, the log layer over read-only entries (2026-10-15, branch `raft-retarget`)
- Retargeting raft to v3.7, stage R1: the model final and ported, raftpb for protobuf-go v2 (2026-10-15, branch `raft-retarget`)
- Retargeting raft to v3.7, stage R0: the parallel tree, the inventory, the design (2026-10-15, branch `raft-retarget`)
- Open work: the client→server path for Put/Get (and Delete/Txn), next steps (2026-10-15)
- Unit T2: every KV operation as a persistent atomic update on the whole state (2026-10-15, branch `worktree-backend`)
- Merge M1: `origin/lean` (the vertical slice's V2b, porcupine) into unit T1 (2026-10-15, branch `worktree-backend`)
- Merge: `worktree-raft-rest` into `lean` (2026-10-15)
- Snapshots at the public API (stage S) (2026-10-15, partial)
- node.go and the register under reconfiguration (stage N) (2026-10-15)
- The new ReadIndex and proposal specs (stage R) (2026-10-14)
- The single-voter read-index fix (2026-10-14, stage F)
- Reconfiguration, stage B7, part 2: the `RawNode` API in the dynamic model (2026-10-14)
- Reconfiguration, stage B8 (snapshots at a changing configuration) (2026-10-14)
- Reconfiguration, stage B7, part 1: `raft.Step` in the dynamic model (2026-10-14)
- Reconfiguration, stage B8 (standalone part): snapshots carrying a configuration (2026-10-14)
- Reconfiguration, stage B6: the read-index guarantee under reconfiguration, at the model level (2026-10-14)
- Reconfiguration, stage B5: safety under reconfiguration, at the model level (2026-10-14)
- Reconfiguration, stage B4: the ghost state shaped for dynamic configurations, at a static configuration (2026-10-14)
- Reconfiguration, stage B3: the model with what reconfiguration reads, at a static configuration (2026-10-14)
- Reconfiguration, stage B2: the refinement on `StepC`, at a constant configuration (2026-10-14)
- Reconfiguration, stage A3: `stepLeader` and snapshots at any configuration (2026-10-14)
- Reconfiguration, stage B1: adversarial review (2026-10-14, parallel task 3)
- Parallel tasks 1, 2, 4, 5 (2026-10-14, notes/parallel-work.md)
- Reconfiguration, stage B1: the safety argument on paper, its pure foundation (2026-10-14)
- Reconfiguration, stage A2: the raft functions at any configuration (2026-10-14)
- Reconfiguration, stage A1: the foundation for arbitrary configurations (2026-10-13)
- Reconfiguration, stage D: `ApplyConfChange` for an unchanged configuration (2026-10-13)
- Reconfiguration, stage L: learners (2026-10-13; parts 1-3 done, with the limits below)
- Leader transfer at the node layer and in the register (2026-10-13)
- Reconfiguration, stage D: conf-change entries in the log as data (2026-10-13)
- Leader transfer and the rest of the message types (2026-10-13)
- Read-index (`ReadOnlySafe`) (2026-10-13, branch `worktree-raft-rest`)
- The register's linearizable reads by read index (2026-10-13)
- Reconfiguration, stage 0: the conf-change messages and their encoding (2026-10-13)
- `MemoryStorage`: the rest of the storage (2026-10-12)
- `confchange`, `quorum`, `tracker`: general specs for reconfiguration (2026-10-12)
- Porcupine: complete on linearizable traces, and a generic driver traced as etcd's robustness tests (2026-10-14, branch `worktree-porcupine`)
- Unit C (porcupine): `checkParallel`, `checkOperations`, `CheckOperations*` (2026-10-14, branch `worktree-agent-a737c43dbb7a0d1b3`)
- Unit D (porcupine): the generic driver `examples/lib/lintest` (2026-10-14, branch `worktree-agent-ac7993c0361a09294`)
- Unit E (porcupine): the instance `examples/lib/lintest/counter` (2026-10-14, branch `worktree-agent-afea469cf4311342e`)
- Unit T1: Put and Get as persistent atomic updates linearized by raft (2026-10-14, branch `worktree-backend`)
- Adequacy for a minimal client example: what is left (2026-10-14; superseded)
- Unit A2: the server's auth premises in forms the real auth store meets (2026-10-14, branch `worktree-backend`)
- The vertical slice: client to server
- The watch slice
- Unit C2a: a `Get` after a `Put` sees the `Put` (one server) (2026-10-14, branch `worktree-backend`)
- Unit P3b: the server end of the gRPC boundary (2026-10-14, branch `worktree-backend`)
- Integration I1: the Links of units P1b, P2, P3a (2026-10-14, branch `worktree-backend`)
- Unit P3a: the client's retry interceptor proved, `rpctypes.Error` proved (2026-10-14, branch `worktree-backend`)
- Unit P2: the auth store's request side (2026-10-14, branch `worktree-backend`)
- Units P1/P1b/P4: the etcd leaf functions on the request path (2026-10-14, branch `worktree-backend`)
- Unit C1: the client meets the server (2026-10-14, branch `worktree-backend`)
- The backend (`server/v3/storage/backend`, 2026-10-12/13, branch `worktree-backend`)
- Perennial `a54e1999f`: the proof layout (2026-10-12)
- The request path (`v3rpc`, `v3_server.go`, `wait`, `idutil`)
- Build performance (2026-10-12, branch `proof-perf`)
- Parallel elaboration and tactic state (2026-10-12, branch `flaky-iframe`)
- etcd's server: the raft wrapper (`server/v3/etcdserver/raft.go`): proved (2026-10-12)
- Perennial `5857c495a`: soundness fixes (2026-10-12)
- The server's apply package (`server/v3/etcdserver/apply`)
- Standard-library axioms from Perennial (2026-10-12, branch `std-axioms-from-perennial`)
- Adequacy of the register's driver: the closed theorem and its trust base (2026-10-12)
- Merge: lean into mvcc, the hook (2026-10-12)
- Merge: lean into mvcc, the request path (2026-10-12)
- Merge: lean into mvcc, the request path's unit 4d (2026-10-13)
- Merge: lean into mvcc, the request path's unit 4c (2026-10-13)
- Merge: lean into mvcc, the backend meets the compaction (2026-10-13)
- Merge: lean into mvcc, the request path's unit 4b (2026-10-13)
- Merge: lean into mvcc, the request path's unit 4a (2026-10-13)
- Merge: lean into mvcc, the request path's unit 3b (2026-10-12)
- Merge: lean into mvcc (2026-10-12)
- The store's compaction (2026-10-13, branch `mvcc`)
- The watchable store (2026-10-11, branch `mvcc`)
- Small etcd axioms (2026-10-12)
- The server's txn package (`server/v3/etcdserver/txn`)
- Merge: mvcc into lean (2026-10-11)
- mvcc: the KV core, phase one (2026-10-10)
- Recipes (`client/v3/experimental/recipes`)
- Perennial `cb6a5921e`: one `AllG` (2026-10-11)
- The register's cluster driver: a closed program, safe from package initialization (2026-10-11)
- Panic and recover: Perennial's panics adopted, the STM's axioms gone (2026-10-10)
- client/v3/leasing: the protocol premise and the lease cache (2026-10-10)
- Merge: the register, `node.go` and thread tokens (2026-10-10)
- STM (2026-10-10)
- Election (2026-10-10)
- Mutex: mutual exclusion (2026-10-10)
- The register example: verified over raft, logically atomic (2026-10-10)
- `node.go`: the concurrent `Node` (2026-10-10)
- bbolt: not goosable as written; the `unsafe` it needs (2026-10-10)
- `node.go` groundwork: abandoning a `Ready`, pre-vote off, the messages' terms (2026-10-10)
- `RawNode.Ready` split: `readyWithoutAccept` and `acceptReady`, for `node.go` (2026-10-10)
- The storage contract: a pending append, for `node.go` (2026-10-10)
- Merge: upstream's RawNode work (2026-10-10)
- `RawNode.Step`: a `MsgApp` between `Ready` and `Advance` (2026-10-10)
- The `Advance` gap closed (2026-10-10)
- `RawNode.Campaign`, `RawNode.Step` (2026-10-09)
- `raft.Step` frames the log and bounds the term (2026-10-09)
- Perennial `f52ce33dc`; retargeting raft to upstream (2026-10-09)
- Perennial `7d0b56b07`: Goose with per-iteration loop variables (2026-10-09)
- Merge: the cache as shipped and client/v3/concurrency (2026-10-09)
- The cache as shipped: shared writers, a revision bound, no code change but the fix (2026-10-09)
- client/v3/concurrency: the transaction and lease model, Session (2026-10-09)
- Perennial models of `fmt.Sprintf`, `strings.Join`, `crypto/rand.Int` (2026-10-09)
- The TCB and verified-code scripts: generic, per-collection trust base (2026-10-09)
- Sorry-free (2026-10-09)
- The cache: linearizability as a model fact, `etcdReached` (2026-10-09)
- Merged with upstream's server work (2026-10-09)
- Perennial `8c33774d0`: Goose without `-lean` (2026-10-09)
- Merged with upstream's layout (2026-10-09)
- Done (at `857d09190`)
- etcd `cache`: the `EtcdCache` library (2026-10-08; translation only, no proofs)
- The cache's btree: verified (`Proof/k8s_io/utils/third_party/forked/golang/btree/`)
- Next
- Differences from the Rocq besides the language
- etcd's server: the consistent index and the apply thread (`server/v3/etcdserver`): proved (2026-10-09)

## bboltfs's crash side on Fs v2 (2026-11-07, done 2026-11-09)

**Re-proved over durable zeros (2026-11-09, fork I1):** round 4 (`notes/axiom-review/fs-v2-r4.md`,
U1) refuted the ordered-growth rule the first proof used; on the stock-ext4 configuration the semantics now has
durable zeros instead (`Impl.lean`'s header), and the proof follows: a meta slot a crash leaves is
zeros (its page past the crash's size), its durable version (past the old last page: zeros, by
`OsMeta.dz`), its page cache's, or a page cut of the write in flight (`slotCand`,
`crashSeen_secAny`). `bootCrashSafety`'s statement is unchanged; no `sorry`. The text below
describes the first proof.

**Proved** (fork B1, branch `fs-v2`): `Proof/.../bboltfs/Results.lean`'s `bootCrashSafety :
BootCrashSafety dir` (`BootNoTear.lean`: the boot program over `fsExtsSemanticsWithS NoTearStep
NoTearCrash`, from `FsInit` with `dir` a root and `dir/db` absent, executions with fewer than
`2 ^ 30` live threads: no stuck thread, no unrecovered panic), by `fsSQ_crash_adequacy` with
`noTearStep_keeps`; hypotheses as crashlog's (`Hinit_wp`, the `os.file`/`os.fileStat` field
instances); no `sorry`; its axioms are Lean's and the translation's axiomatized types.

P1 (no checksum collision on a torn meta) is replaced by a program-logic fact and the no-tear trace
assumption (`GooseLang/Ext/Fs/NoTear.lean`): `OsMeta.vk` and `crashSeen_sec`/`crashSeen_secAny`, a
sector whose versions are known comes back whole. What the port needed beyond v1:

- **The stale tail** (found 2026-11-07): `init` grows a short file over its last page, whose bytes past
  the size are the disk's (a crash may keep the grown size with them, ext4 measured). Handled by
  `crashSeen_secAny` (`GooseLang/Ext/Fs/CrashSecAny.lean`: any sector, past the size included; the
  durable version is excluded for a sector that is the first of its page, known fresh and covered,
  `FreshCov`), `initMeta`/`metaOf` knowing the durable bytes through the last page (`pageUp`), and
  `Good`'s `RawOk` (a short file's meta slots invalid as its sectors hold them, and no
  `FALLOC_FL_KEEP_SIZE` blocks). `Good` also records that the file is on disk (`ofDisk`).
- `frChange` keeps `fr` when the change starts inside the file (`lo ≤ S`) and covers through the new
  size's last page (was `lo ≤ p`), so that a retried page-aligned write keeps it (`WReach.fr_keep`).
- `CrashOk`: `crashRaw`/`slotCand` (the raw slots from `crashSeen_secAny`), `fileOkS_crashRaw`.
- `CrashImg`: init's first write (`initIdle`, `initW1St`, `initW1_dead`, `fileOkS_slotsDead`), its
  meta writes (`initMid`, `initMid_wreach`, `initMid_synced`), the commit side as before; `dbOk`.
- `DB.init`, `DB.mmap`/`munmap`, `close`/`Close`, `Get`, `commit`/`Commit` crash specs and proofs
  over `csOwnF` (by inode); the meta write's obligation over `durSlot`/`cacheSlot`/`writeSlot` with
  `vk` known after the data page's sync (`metaW_obl`); `Open` over the tree (`StartSt`, `openStart`
  from the file on disk or a new one); `BootMinibolt`; `csInv_crash_keep` also gives the history's
  crash (`TreeCrashed`).

Not done: `Snapshot`'s crash spec (BootMinibolt does not call it). The v1 text is in `old/osfs-v1/`.

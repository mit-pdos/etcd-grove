# `NewPeerHandler_dist` from its routes: the assembly plan (#85, h27, 2026-12-05)

Goal: replace `axiom etcd_dist.NewPeerHandler_dist.wp_proof` (`Proof/.../examples/etcd/dist/NewPeerHandlerDist.lean`,
in `etc/tcb-baseline.txt` and the `etcd-dist`/`k8s-dist` collections) by a proof assembled from the peer mux's routes.
Read at `i85-hkvh/2026-12-05` (`3360189969`, `lean` `875a7d0df4` minus one gates commit). Done on this branch:
`etcdhttp/PeerAssembly.lean` (defs, proved, builds) and the composed draft of `etcdhttp.newPeerHandler.spec`
(builds, unlinked; ledger 2026-12-05). Everything else below is a plan.

Go (`server/etcdserver/api/etcdhttp/peer.go:44-82`): `NewPeerHandler(lg, s)` is
`newPeerHandler(lg, s, s.RaftHandler(), s.LeaseHandler(), s.HashKVHandler(), s.DowngradeEnabledHandler())`, which builds
the members and promote handlers (`s.Cluster()`), a `ServeMux`, and registers `/` (`http.NotFound`), `/raft`, `/raft/`,
`/members`, `/members/promote/`, `/leases`, `/leases/internal` (if the lease handler is not nil), `/downgrade/enabled`,
`/members/hashkv` (if not nil) and `/version` (`HandleFunc(versionHandler(s, serveVersion))`).

The mux's axiom (`http.mux_handlerOk_spec`) asks every registered handler to be a `handlerFor H a Rs pats p h` **at
one common `Rs`**, the resource each request borrows. So the assembly is: each route's spec at its own need `X_r`,
lifted to the common `Rs` (`http.handlerFor_lend`: `Rs` lends `X_r`, `http.rsLends`), plus each route's protocol
premise discharged at `raftProto`.

## 1. The routes, as they stand

| Pattern | Spec | Its need `X_r` (per request) | Protocol premise | At `raftProto` | State |
|---|---|---|---|---|---|
| `/` | `http.NotFound.spec` (`Proof/net/http/NotFound.lean`, over `Error_spec`) | none | its `404` at `notFoundBody`, `hdrsReady` with `[]` | `peerMuxAnsOk_raft` **(new, proved)** | proved, not linked in the server |
| mux itself | `mux_handlerOk_ok`, `NewServeMux_ok`, `Handle_ok`, `HandleFunc_ok` (axioms) | — | the mux's `404`/`307` at Go's bodies; `godebugHttpmuxgo121 ≠ "1"` | `peerMuxAnsOk_raft` | boundary |
| `/raft`, `/raft/` | `EtcdServer.RaftHandler.spec`: `handlerOk (raftHttpNet (netRh γn)) a (srvServeRes γn τ)` | `srvServeRes γn τ` (the transport's reader token and `R`) | built in (`raftHttpNet`); `godebugHttpmuxgo121 ≠ "1"` | — | proved, linked |
| `/members` | `etcdhttp.peerMembersHandler.ServeHTTP.spec clusterOk` (branch `peermembers/2026-12-04` @ `b2d1ebd6b9`; `clusterOk = rcClusterOk`) | none (any `Rs`) | `peerMembersProtoOk` | **missing; not dischargeable as stated** (below) | draft, one `sorry` at `Encode` (waits on M1, `json-marshal-elems`) |
| `/members/promote/` | `peerMemberPromoteHandler.ServeHTTP.spec` (draft, no proof) | — | — | — | **dropped from #85** (#85 7398355843); see §4 S5 |
| `/leases`, `/leases/internal` | `leasehttp.leaseHandler.ServeHTTP.spec` (proved, **not linked**: only `NewHandler`, `RenewHTTP` are) | `levelTok 0` | `leaseProtoOk` (with `leasePath R`, `¬streamed`) | `raftProto_leaseProtoOk` | proved; constructor `EtcdServer.LeaseHandler` has **no spec** (translated) |
| `/members/hashkv` | `EtcdServer.HashKVHandler.spec` → `handlerFor … iprop(levelTok 0 ∗ mvccReaders γ 1) pats hkvPath` (this branch, `i85-hkvh`) | `levelTok 0 ∗ mvccReaders γ 1` | `hkvProtoOk` | `hkvProtoOk_raft` | proved, unlinked: rests on the interim axiom `mvcc.store.hashByRev.wp_proof` (S6 (B)) |
| `/downgrade/enabled` | `EtcdServer.DowngradeEnabledHandler.spec` → `handlerFor … (srvReadReader s γr) pats dgPath` | `srvReadReader s γr` | `dgProtoOk` | `dgProtoOk_raft` | proved, linked |
| `/version` | `etcdhttp.versionHandler.spec` → `handlerFnFor … (srvBemuReader sp) pats verPath f` | `srvBemuReader sp` (item (1) adds a level of a thread token, `version-handler-bemu.md`) | `verProtoOk` | `verProtoOk_raft` **(new, proved)** | proved over `EtcdServer.StorageVersion.spec` (unproved; **deferred**, coordinator-E 7426660907) |

The constructors' preconditions (once, at `NewPeerHandler` time, not per request): `HashKVHandler`: `hkvSrvOk s γ`,
`srvLgReader s` (in and out: `s.Logger()`), `[ThreadBoundLe GF (2^30)]`; `DowngradeEnabledHandler`: `dgSrvOk s γr F`,
`srvLgReader s`; `NewHandler` (inside `LeaseHandler`): `lessorInv lp γl ∗ lessorRdPool γl ∗ waitchOk wc ∗ ⌜threadBound ≤
2^30 - 1⌝`; members: the cluster field and `rcClusterOk`; version: `verSrvOk sp`; all of them `isPkgInit` of their
package (`etcdhttp`'s gives `etcdserver`'s and `leasehttp`'s).

### Defects found in the drafts (proof-internal; ledger 2026-12-05 for the first three)

- **`newPeerHandler.spec`'s route arguments were `handlerOk`s** (`optHandlerOk`), which no route constructor gives
  (they give `∀ pats, handlerFor … p h`). Restated: `routeOk H a Rs ps h` (nil, or `handlerRegOk` and `handlerFor` at
  each pattern of `ps`).
- **The draft protocol premises are not dischargeable by `raftProto`.** `peerMuxProtoOk`, `peerVersionProtoOk`,
  `peerPromoteProtoOk` (`PeerMuxDefs.lean`) admit their statuses at every request and every body; `raftProto`'s
  `/members` clause (`raftRespOk`: any answer to `GET /members` is `membersBodyOk ∧ membersElemsOk`) refutes that at
  `GET /members` with a `[null]` body. Replaced by `peerMuxAnsOk` (only Go's `404`/redirect bodies, which is all the
  mux's axiom and `NotFound.spec` ask) and the path-narrowed `verProtoOk`; both proved at `raftProto`.
- **The draft was generic over the server interface** (`srvOk`); the only implementation is `*EtcdServer`. Restated
  over `sp : Loc`, with `isPkgInit etcdhttp` and the `httpmuxgo121` premise.
- **`peerMembersProtoOk` (on `peermembers`, after D2) is still not dischargeable**: its `protoAdmits P [405, 400] …`
  conjunct admits `405` and `400` at every request and body, including `GET /members` with a `[null]` body. What the
  handler does is narrower: `405` only when `R.meth ≠ GET` (`allowMethod`), `400` only when `R.path ≠ "/members"`
  (which the mux never routes there: `/members` is an exact pattern). Fix (the branch's owner, a ledger addendum):
  admit `405` at `R.meth ≠ GET` and `400` at `R.path ≠ membersPath`, any body; then `peerMembersProtoOk_raft` is
  `raftProto_resp_of'` three times.

## 2. The per-request resource `Rs`

One route runs per request, so `Rs` must lend each `X_r`, not hold their sum. The union of needs: `srvServeRes γn τ`
(raft), `levelTok 0` (lease, hashKV), `mvccReaders E.γ 1` (hashKV), `srvReadReader s ρ.rd` (downgrade),
`srvBemuReader s` (version) and, after item (1), the backend reader pool's level (version).

Where the caller can get `httpProcSlots = 2^29` copies of each (`PeerServe_dist.specG` passes them to `Serve_ok`):

- **`srvServeRes γn τ`: available.** `NewServerR`/`NewServer` carve `httpProcSlots` transport reader tokens
  (`NewServerR.lean:1711-1726`), carried by `memberBuilt` and handed out by `memberBuilt_split`.
- **`levelTok 0`: no source, and none is possible from the member.** `levelToks l n ⊢ ⌜n < threadBound⌝` and the dist
  line runs at `ThreadBoundLe GF (2^28)` (`Serve_dist.spec`), so `2^29` copies of anything holding a level token are
  `False`. The only source is the handler's own goroutine: Go's `Serve` runs each connection on a goroutine it forks
  (`go c.serve(connCtx)`, `net/http/server.go`; HTTP/2: `go sc.runHandler`), and the model's `Fork` hands the forked
  thread a fresh token (`wp_fork_tok`, from the thread fuel, not from the forking thread). `Serve_spec` (trusted) does
  not pass that token to the handler. **Statement change S1.** (gRPC's server already does this: its runs hold
  `threadTokBelowTop`, `InvGrpcBase.lean`.)
- **`mvccReaders E.γ 1`, `srvReadReader s ρ.rd`, `srvBemuReader s`: counted; a pool, and the right one exists.**
  `srvRunPool s E γr` (`InvServe.lean`) is a persistent thread pool at level 3 whose item is exactly
  `mvccReaders E.γ 1 ∗ srvReadReader s γr ∗ srvBemuReader s`, built by `srvRunPool_init` from `srvServeStock` and
  `srvRunReadStock`. Its bound argument (each live thread holds one level-3 token) covers gRPC runs and peer requests
  together, so they share it; a second pool from split stocks would need `threadBound ≤ 2^27 + 1`, a lower top-level
  thread bound. **But the pool is built at the gRPC serve step, inside `Serve_dist`'s axiom** (`memberUpL` carries the
  raw stocks), and `MainLogger` calls `NewPeerHandler` before `Serve_dist`. **Statement change S3**: build the pool at
  the split before `Start` and let `memberUpL`/`memberUpOnL`/`memberUpLK` carry `srvRunPool s E ρ.rd ∗ srvRevokeBuilt
  s E` instead of the stocks. To check first: r5's D6 kept the stocks raw "so that a member that never serves returns
  the store's tokens to its stop" (`etcdstart/Defs.lean:498`); in the dist line every member serves (`holdForever`),
  but the crash line (`dist/crash/MemberCrashBoot.lean`) and `StopReaders`' drain must be checked against a pool built
  earlier.

So, with S1 and S3:

- **`Rs_peer = peerReqRes γn τ ∗ threadTok`**, `peerReqRes γn τ = srvServeRes γn τ` unchanged (the counted part, which
  `PeerServe_dist` already gets `httpProcSlots` of); the thread token is `Serve`'s.
- **The pool is persistent**, so it goes in `NewPeerHandler_dist`'s precondition, not in `Rs`.
- **`rsLends Rs_peer X_r` per route** (small lemmas, to write): raft: frame the token (`rsLends_frame`); lease:
  `threadTok ⊣⊢ levelTok 0 ∗ threadTokFrom 1`; hashKV: `levelTok 0`, and `threadPool.borrowL` at level 3 for the
  item, framing its other two parts; downgrade: `borrowL` at 3, keep `srvReadReader`; version: `borrowL` at 3, keep
  `srvBemuReader`, plus item (1)'s level, which must be the backend pool's own level, not a whole `threadTok` (level 3
  is on loan): **a constraint on item (1)'s restatement of `StorageVersion.spec`/`versionHandler.spec`.**
  Detail: `borrowL` gives `▷ R`; `handlerFor_lend` runs under `fupd_wp`, with no step to strip a later, so the items
  must be timeless (`borrowL_timeless`; `mvccReaders` is `ownToks`, the two reader slots `ownRWMutex`'s: to check) or
  `rsLends` needs a step.

The constructor-time resources: `isPkgInit etcdhttp`; one `srvLgReader s` borrowed and returned twice
(`HashKVHandler`, `DowngradeEnabledHandler`; `memberUpL` holds one, or `raftPool (srvLgReader s)` at level 1 from
`srvRevokeBuilt` with the caller's token); the persistent facts `hkvSrvOk s E.γ`, `dgSrvOk s ρ.rd F`, `verSrvOk s`,
the lessor's (`srvLeaseRd s E m`: `NewHandler`'s premises; at lease mode `none` `s.lessor` may be nil, and
`LeaseHandler` returns nil), the cluster's (`rcClusterOk`), and the pool. All are in `memberUpL`'s persistent part or
derivable from it; proposal: one sealed persistent `srvPeerServeOk s E ρ` in `etcdserver`, provided from `memberUpL`
by a lemma, taken by `NewPeerHandler_dist.spec` (the footprint, not `memberUpL` itself).

## 3. The protocol: each premise at `raftProto`

| Premise | Lemma | State |
|---|---|---|
| `peerMuxAnsOk` (mux `404`/`307`, `NotFound`) | `etcdhttp.peerMuxAnsOk_raft` | **proved here** |
| raft handler | built into `RaftHandler.spec` | proved |
| `peerMembersProtoOk` | `peerMembersProtoOk_raft` | missing; needs the narrowing in §1 first |
| `leaseProtoOk` | `raftProto_leaseProtoOk` | proved |
| `hkvProtoOk` | `hkvProtoOk_raft` | proved |
| `dgProtoOk` | `dgProtoOk_raft` | proved |
| `verProtoOk` | `etcdhttp.verProtoOk_raft` | **proved here** |
| promote route | `etcdhttp.promoteRouteOk_of_excluded` (vacuous route, given a protocol that admits no request under `/members/promote/`) | proved here; `raftProto` does not exclude it today (S5) |

Routing facts: `http.exactPat_of_muxRoute` (proved here) gives `R.path = p` for the exact patterns (`/leases`,
`/leases/internal`: the lease spec's `leasePath R`); `reqBody_fixed` gives the lease and hashKV specs'
`bodyReader rd R []` from `¬streamed` (in `leaseProtoOk`, `hkvProtoOk`).

## 4. Statement changes the assembly implies (for coordinator-E)

**S1. `http.Serve_spec` (trusted, `Proof/net/http/Boundary.lean:1217`; axiom `Serve_ok`)**: each handler invocation
gets the forked goroutine's thread token.
- Before: `{{ httpListenerAt l a (H.proto a) ∗ handlerOk H a Rs h ∗ [∗list] _ ∈ replicate httpProcSlots (), Rs }}`
- After: `{{ httpListenerAt l a (H.proto a) ∗ handlerOk H a iprop(Rs ∗ threadTok) h ∗ [∗list] _ ∈ replicate
  httpProcSlots (), Rs }}`
- Why true: Go forks a goroutine per connection (and per HTTP/2 stream) and runs the handler there; the model's `Fork`
  gives the forked thread its token (`wp_fork_tok`). A handler's post gives it back (`handlerOk`'s `Rs ∗ handlerDone`),
  as a goroutine's `ThreadExit` does. Needs the axiom review and Go evidence the rules ask for a trusted change.
- Callers (mechanical: frame the token, `handlerOk_frame`): `PeerServe_dist.wp_proofG`, `etcdstart/NewMember.lean`,
  `etcdstart/StartMemberAuth.lean`, `auth3/startMember.lean`, `restart`/`restartN` (`Swap.lean`'s switch handler).

**S2. `NewPeerHandler_dist.spec` (the axiom's statement; `Spec/.../dist/NewPeerHandlerDist.lean`) and
`PeerServe_dist.specG` (a theorem)**:
- Post, before: `http.handlerOk (raftHttpNet (netRh γn)) pa (peerReqRes γn τ) h`; after:
  `http.handlerOk (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok) h` (and `PeerServe_dist.specG`'s
  pre likewise, its copies still of `peerReqRes γn τ`).
- Pre, added: the premise `net.http.godebugHttpmuxgo121 ≠ go!"1"` (the mux's axioms and `RaftHandler.spec` take it);
  `isPkgInit etcdhttp`; `srvPeerServeOk s E ρ` (persistent, §2); `srvLgReader s` in and out (or `threadTok` in and
  out, borrowing `raftPool`).
- The docstring's promote gap goes once S5 is settled.

**S3. `memberUpL`, `memberUpOnL`, `memberUpLK` (`dist/MemberLessor.lean`; named by the axiom `Serve_dist.spec` and
its `Canonical`/`R`/`K` variants)**: `srvServeStock s E ∗ srvRunReadStock s ρ.rd` replaced by `srvRunPool s E ρ.rd ∗
srvRevokeBuilt s E`, the pool built (`srvRunPool_init`) at `memberBuilt*_split` before `Start`. A change of what the
`Serve_dist` axiom takes (the pool, not the stocks it builds the pool from). `etcdstart`'s non-dist `memberUp` and
its proved `Served.lean` can stay as they are.

**S4. Top level: `etcd_robust.spec`, `etcd_robust_nocrash.spec` (`Spec/.../examples/etcd/dist/TopLevelRobustness.lean`)**
gain the approved `httpmuxgo121` initial-state assumption (#85 7401319480), as `k8s/all` and `etcd/all` already have
it: once `NewPeerHandler_dist` is proved, its proof uses `mux_handlerOk_ok`, `HandleFunc_ok` and `RaftHandler.spec`,
which take it. (Today the dist line does not need it only because the axiom hides the mux.)

**S5. The promote route** (#85 7398355843: out of scope; the dist statements still claim it, with the documented gap).
The assembly takes it as the obligation `promoteRouteOk`; one of:
- (a) #84's design (upamanyus worker): `raftProto.req` gains `¬ (promotePfx <+: R.path)`, `namesOnlyReq` likewise
  (trusted), `RenewHTTP`/`TimeToLiveHTTP` take a premise that their URL's path is not under it (trusted), which the
  callers get from **a peer-URL shape invariant** in the cluster store (every member's peer URL has an empty path,
  `types.NewURLs`), about a week of membership-invariant work. Then `promoteRouteOk_of_excluded` closes the route
  with no proof of the promote handler.
- (b) M7: prove the promote handler (10-15 session-days, `notes/membership-plan.md`).
- (c) Interim: the obligation at `raftProto` stays an axiom of its own (`promoteRoute_raft`, narrower than today's:
  one route instead of the whole handler, the same known gap). A new axiom replacing a wider one: needs approval.

**S6. The `/version` route** (deferred). Its proof rests on `EtcdServer.StorageVersion.spec`, which h25 found **false
of the fork** for a call after `Cleanup` (`version-handler-bemu.md`, item (1)(b)). The Link must not take that
statement as an axiom. Interim choices: keep `versionHandler`'s route as an axiom stated at the route
(`handlerFnFor … verPath`, at `raftProto` and `Rs_peer`), after checking it is true of Go (a peer `/version` request
after `Cleanup`: the peer server is not stopped by `Cleanup` in the dist program, which never stops; the crash line
needs a look), or wait for (2b) + item (1). Either way the assembly treats it as a callee hypothesis, as the
coordinator-E ruling says.

**Not a statement change**: `store.hashByRev` (hashKV's remaining callee, another helper) and M1 (`/members`'
`Encode`) only gate linking.

## 5. Order of work and estimate (session-days, after the decisions)

1. Done here: `PeerAssembly.lean` (`rsLends`, `handlerFor_lend`/`handlerOk_lend`/`handlerFnFor_lend`, `routeOk`,
   `peerMuxAnsOk`(+`_raft`), `exactPat_of_muxRoute`, `verProtoOk_raft`, `promoteRouteOk`(+`_of_excluded`),
   `handlerFor_excluded`); the composed draft of `newPeerHandler.spec`.
2. To coordinator-E, as one item: S1, S2, S3, S4; S5's choice; S6's interim.
3. Proof-internal, independent of the decisions, in parallel:
   - `EtcdServer.LeaseHandler.spec`/proof (`nil` at a nil lessor, else `NewHandler(s.lessor, s.ApplyWaitCommit)`;
     `ApplyWaitCommit.spec` exists) giving `routeOk … [/leases, /leases/internal]` at `levelTok 0`, through an
     adapter from `leaseHandler.ServeHTTP.spec` (`reqBody_fixed`, `exactPat_of_muxRoute`); link both. 1.
   - `peerMembersProtoOk`'s narrowing and `peerMembersProtoOk_raft` (with `peermembers`' owner), the members adapter
     (constructor + `ServeHTTP` → `handlerFor … membersPath`). 0.5, after M1.
   - `newPeerHandler.wp_proof` over the composed spec: ten registrations (`litPathPat`, distinct patterns), the
     `NotFound` adapter (`HandleFunc` → `handlerFor_HandlerFunc`), the members and promote constructors,
     `versionHandler`, `mux_handlerOk_ok`. 1.5-2.
4. After S1-S3 land:
   - `rsLends Rs_peer X_r` for the five needs (§2; check the items' timelessness). 0.5.
   - The pool moved before `Start` (`memberBuilt*_split`), `srvPeerServeOk` from `memberUpL`, `MainLogger`,
     `MainLoggerRun`, `MemberCrashBoot`, `AdequacyMember` and the S1 callers. 1.5-2.
   - `NewPeerHandler_dist.wp_proof`: `NewPeerHandler`'s body (the interface conversion, the four method calls on
     `*EtcdServer`), then `newPeerHandler.spec` at `raftHttpNet`, `Rs_peer`, with §3's lemmas. 1.
   - Link entries (`etc/link-lean-first-server.txt`, and the dist line's), `tcb-report --check --update` (the axiom
     goes; S5(c)/S6's route axioms, if chosen, come), gates. 0.5.

Total about 6-8 session-days after the decisions, not counting `store.hashByRev`, M1, `/version`'s (2b) and item (1),
or S5 (a)/(b).

**Blockers**: S1 (no token source for the lease and hashKV routes without it), S3 (the pool), S5 and S6 (what stands
in for the two routes that stay unproved); M1 and `store.hashByRev` for linking `/members` and `/members/hashkv`.

## 6. S5/S6 drafts (h33, 2026-12-05; branch `i85-rax/2026-12-05`, not linked)

coordinator-E's rulings (#85 7429507165): S5 (c), S6 (ii). Each route axiom is a per-function triple at
`raftHttpNet (netRh γn)`, named `<F>.specRaft`/`<F>.wp_proofRaft` beside the function's own `.spec`:

| Route | Axiom | Per-request need | Consumed through |
|---|---|---|---|
| `/members/promote/` (S5) | `etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft` | `peerReqRes γn τ` (the whole-handler axiom's) | `promoteRouteOk_of_specRaft` (`promoteRouteOk` now names the cluster: ledger) |
| `/version` | `etcdhttp.versionHandler.wp_proofRaft` | `srvBemuReader sp ∗ mvccReaders γ 1` (`verStoreOk sp γ`) | `verRouteOk_of_specRaft` |
| `/members/hashkv` | none at the route (S6 option (B), #85 7431609045): the proved route over the axiom `mvcc.store.hashByRev.wp_proof` (`Proof/.../mvcc/store__hashByRev.lean`) | `levelTok 0 ∗ mvccReaders γ 1` (as proved) | `HashKVHandler.spec`'s post at `hkvProtoOk_raft` |
| `/members` | none: the proved route (`peerMembersHandler.ServeHTTP.wp_proof`, landed `503489c428`, with `peerMembersProtoOk_raft`) | any `Rs` | `membersRouteOk` |

`/version`'s store token is the witness that `Cleanup` has not run (it takes all `mvccReaderN` tokens and returns
none); the run pool's item carries it. `versionHandler.specRaft_of_spec` shows the `/version` axiom is implied by the
proved spec (with its unproved callee). For `/members/hashkv`, coordinator-E chose (#85 7431609045, option (B)) the
smaller trust base the review recommended: the draft route axiom `EtcdServer.HashKVHandler.wp_proofRaft` is deleted
and `store.hashByRev.spec` is assumed (`mvcc.store.hashByRev.wp_proof`), so the proved route can be linked. The
review's correction (`notes/axiom-review/peer-routes-s6.md`, A1): the backend model does track that every
`Key`-bucket key is well formed (the store's view, `restoreImageM`/`imageOk` through `keyView`, is the whole bucket);
what a proof of `hashByRev` lacks is the read side, a spec of the bucket walk (`keyForEach`) yielding that view.
Reviews: `notes/axiom-review/peer-routes-s6.md`, `peer-promote-s5.md`; all three axioms approved #85 7431609045. Vocabulary `etcdhttp/RouteAxDefs.lean`,
lemmas `etcdhttp/RouteAxCheck.lean`. To use them, `newPeerHandler.spec` replaces its `/version` premises
(`verSrvOk`, `verProtoOk`, `rsLends Rs (srvBemuReader sp)`) by `verRouteOk H a Rs sp`, and its `/members` ones
(`clusterOk`, `peerMembersProtoOk`) by `membersRouteOk H a Rs lg cl` (the lead's call). Go evidence:
`examples/axiomcx/peerroutes`.

## 7. `newPeerHandler.wp_proof` (h34, 2026-12-05; branch `i85-nph/2026-12-05`, not linked)

`etcdhttp.newPeerHandler.spec` now takes each mux-built route as its obligation (ledger addendum): `membersRouteOk H a
Rs lg cl`, `promoteRouteOk … cl`, `verRouteOk H a Rs sp`, `peerMuxAnsOk` for `/` (premises `peerMembersProtoOk`,
`verProtoOk`, `clusterOk`, `verSrvOk`, `rsLends Rs (srvBemuReader sp)` dropped). Proved
(`Proof/.../etcdhttp/newPeerHandler.lean`) over `NewServeMux_spec`, `Handle_spec`, `HandleFunc_spec`,
`mux_handlerOk_spec`, `NotFound.spec`, `EtcdServer.Cluster.spec`: the members and promote constructors run as translated
(their read-only structs are what the two obligations quantify over), the ten registrations over a local invariant
`nphMuxInv` (registrations at patterns of a known list, each a `handlerFor` under any pattern list), the three `nil`
checks (`lease`, `downgrade`, `hashKV`) by `wp_bind` of the `if`. No axiom or `sorry`. Left: §2's `rsLends Rs_peer X_r`
lemmas, `NewPeerHandler_dist`'s proof and the Link (§5, item 4); the hashKV route is the proved
`EtcdServer.HashKVHandler.spec` (its `hashByRev` callee now an axiom, coordinator-E #85 7431609045).

## 8. `NewPeerHandler_dist.wp_proofG` (h37, 2026-12-05; branch `i85-nph/2026-12-05`, not linked)

Proved (`Proof/.../examples/etcd/dist/NewPeerHandlerDistProof.lean`, Lean's axioms only): `NewPeerHandler`'s body
(the four constructors through the `ServerPeerV2` interface, then `newPeerHandler.spec` at `raftHttpNet (netRh γn)`
and `Rs_peer = peerReqRes γn τ ∗ threadTok`), every callee a hypothesis. The lends (`etcdhttp/PeerLend.lean`, defs):
raft (frame), lease (`levelTok 0` of the token), hashKV (`levelTok 0` and the run pool's store token at level 3,
`mvccReaders` timeless by mvcc's `persistent.law`; the item's other parts kept under the later until the give-back,
`etcdhttp.giveBackL_later`, a Perennial fact, `notes/perennial-changes.md`).

**Finding: the run pool's item is not timeless** (its two reader slots are `sync.ownRWMutex`, which holds the lock's
invariant), `borrowL` gives `▷ R`, and a request's `handlerFor` contract gives no later credit (grpc's run contract
has `£ 1`). So `rsLends Rs_peer X` is not provable for the downgrade (`srvReadReader`) and version
(`srvBemuReader ∗ mvccReaders`) routes; only `rsLends Rs_peer (▷ X)` (`peerLend_dgL`, `peerLend_verL`). The
assembly therefore needs those two routes at the need `▷ X`, true of Go (the handler's call is a step before it reads
`X`). Options: (a) restate `downgradeEnabledHandler.ServeHTTP.spec`/`DowngradeEnabledHandler.spec` at `▷ srvReadReader`
(proof-internal, their proofs strip it at the call) and the approved axiom `versionHandler.specRaft` at `▷ (srvBemuReader
∗ mvccReaders)` (an axiom statement change: coordinator-E); or (b) a later credit per request in `handlerFor`/`Serve_spec`
(trusted).

`wp_proofG : NewPeerHandler_dist.specG`, where `specG` is `NewPeerHandler_dist.spec` with the premises
`∀ [ThreadBoundLe GF (2 ^ 29)]`, `srvLevels`, `godebugHttpmuxgo121 ≠ "1"`, `dirHostsDistinct γn.dir`. Hypotheses:
`mvcc.api.persistent.law`, `newPeerHandler.spec`, `LeaseHandler.spec` (as on `i85-lease-route`; the Spec file copied
verbatim), `HashKVHandler.spec`, `peerMembersHandler.ServeHTTP.spec rcClusterOk`, `peerMemberPromoteHandler.ServeHTTP.specRaft`
and `RaftHandler.spec` (the callees' own statements; h38, 2026-12-05: its post and `Transport.Handler.spec`'s now
give `⌜http.handlerRegOk h⌝`, which replaced the hypothesis `RaftHandler.specReg`), and three beyond them:
* `hDg : EtcdServer.DowngradeEnabledHandler.specLater`, `hVerH : etcdhttp.versionHandler.specRaftLater`: the finding;
* `hVer : ∀ s E ρ, srvPeerServeOk s E ρ ⊢ etcdhttp.verSrvOk s`: what h36 (`i85-pso`) adds to `srvPeerServeOk`.

**Statement gaps of `NewPeerHandler_dist.spec` (S2) the proof shows**, beyond S4's `httpmuxgo121`: the thread bound
(`LeaseHandler.spec`: `ThreadBoundLe GF (2 ^ 29)`; `HashKVHandler.spec`: `2 ^ 30`), `srvLevels` (level 3 of the
request's token for the run pool), and the owner of `pa` (`RaftHandler.spec` takes `(netRh γn).owner pa = id`; from
`pa`'s URL in `γn.dir id` only with `dirHostsDistinct γn.dir`, part of `netDirOk`, which the dist callers hold:
`dirD_ok`). `Serve_dist.spec` already takes the first two (at `2 ^ 28`, `srvLevels`).

Left to replace the axiom: the S2 addendum (those premises) and S4; h36's `verSrvOk`; the three strengthened callee
statements; the lease route's two `sorry`s (`leaseHandler.ServeHTTP`); `store.hashByRev` (axiom, approved); M1/members
linking; then the Link (`etc/link-lean-first-server.txt` / the dist line's), `tcb-report --check --update`, gates.

## 9. The S2 addendum and the routes under a later (h39, 2026-12-05; coordinator-E #85 7432141209, ledger)

`NewPeerHandler_dist.spec` gains `∀ [ThreadBoundLe GF (2 ^ 29)]`, `srvLevels →` and `dirHostsDistinct γn.dir →` (the
callers supply the dist line's `2 ^ 28`, by `ThreadBoundLe.pow_succ`, `Serve_dist`'s `srvLevels` and `dirD_ok`;
`MainLogger.wp_runC` takes the bound and `srvLevels`). `specG` is now `godebugHttpmuxgo121 ≠ "1" → spec`. The downgrade
route's proved specs are at `▷ srvReadReader s γr` (`ServeHTTP`'s proof strips it by a later credit of its first
step), the axiom `versionHandler.specRaft` at `iprop(▷ (srvBemuReader sp ∗ mvccReaders γ 1))` (the review's addendum
survives) and the proved, unlinked `versionHandler.spec` at `▷ srvBemuReader sp` (for `specRaft_of_spec`);
`specLater`/`specRaftLater` deleted. `wp_proofG` now takes beyond its callees' specs only the GODEBUG premise and `hVer`
(h36's `verSrvOk`); `hLease` is the lease route's spec as on `i85-lease-route` (two `sorry`s in its proof).

## 10. `verSrvOk` out of `srvPeerServeOk` (h40, 2026-12-05)

With `i85-pso` merged (`srvPeerServeOk` carries `etcdhttp.verSrvOk s`, law `srvPeerServeOk_ver`; `clusterVersionOk`
carries `clusterVersionMono`; `memberUpL*` carry `clusterVersionOk s`), `wp_proofG` takes `srvPeerServeOk_ver` in place
of the hypothesis `hVer`. Beyond its callees' own specs it now takes only S4's GODEBUG premise (`specG`).

Left to replace the axiom: S4's line (`net.http.godebugHttpmuxgo121 ≠ "1"`, discharged at the caller or added to S2);
the lease route's two `sorry`s (`leaseHandler.ServeHTTP`, `hLease` as on `i85-lease-route`); then the Link
(`etc/link-lean-first-server.txt` / the dist line's), `tcb-report --check --update`, gates.

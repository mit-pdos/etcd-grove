# `leaseTimeToLive` proved: `TimeToLiveHTTP` with its body, and the peers' protocol as a cluster law

Owner: upamanyus worker (session fd2397cc), branch `ttlhttp/2026-12-05`. Assigned on #50 (7438314254, 7438343837),
on #89 step 2's route (coordinator-E, #89 7437599709; Upamanyu's direction, #85 7436767608). Status: **plan, for
review on #89**; nothing in Lean changed yet.

**Progress 2026-12-05 (evening):**
- **T1 and T3 (part) are done.** `ClientDo` (one form, a fixed body, errors `http.transportErr`), the law
  `leasehttp.transportErr_notLeaseNotFound`, `respRead_spec`'s EOF clause, and `readResponse` proved over
  `io.limReaderOk`. Reviews: `leasehttp-clientdo`, `http-respread-eof`, `leasehttp-transporterr`.
- **F2 is fixed:** `streamHas` states `Close`. F2b is open.
- **Moved to T5** (#89 7439946139, 7439958784): `RenewHTTP` under (b′) and `promoteHTTPOk`'s host premise. Both need
  `peerAddrsOk`; `RenewHTTP` also needs `roundTripperOk` of `peerRt` (`srvPeerRt` keeps only its type;
  `NewTimeoutTransport`'s post has it).
- **T5 goes next, directly:** `peerAddrsOk`, `srvPeerRt` with `roundTripperOk`, and `RenewHTTP`/`TimeToLiveHTTP`/
  `leaseTimeToLive` proved; then T6.

**Progress 2026-12-05 (late):**
- **T4 parts 1–2 are built** (`de9cab50b7`): the URL clause in the cluster's lock invariant, `Member`'s post, the re-add
  premise of `AddMember`/`applyConfChange` proved in `EtcdServer.apply`, and `dvOk`'s `kc0 = 0`. The ledger entry's
  "As built" bullet records the details.
- **Part 3 (`peerAddrsOk γn`) is proposed deferred to T5**, to go into `rafthttp.memberNet` with the one-triple
  migration (#89 7439166577).
- **T1's shape, revised** (#89 7439166577, awaiting coordinator-E):
  - `Client.Do` cannot be translated: `Request`/`Response` are axiomatized types.
  - Instead, one `Client.Do` axiom at `RenewHTTP`'s contexts, in `leasehttp`. It replaces widening `roundTripperOk`.
  - `respRead_spec`'s post gains the error facts and "`io.EOF` ⇒ the whole body".
  - Then the body is an `io.readerOk`, and `readResponse`'s `ReadAll` of a `LimitReader` is proved over Perennial's
    `io.ReadAll`.
  - `ReadAll_resp_ok` stays (#89 7439205937): `io.ReadAll.spec` needs a stream bound that a raw body lacks.
  - The clause excludes `HEAD`. Its Go check is `examples/axiomcx/readallresp`'s `TestReadAllEOFWhole`.

**Revised 2026-12-05, after decision 1** (#89 7438498301):
- **Gap 3 / T2 is already on lean.** Commit `39ca628ad9` (#89 Q1, #85 7420890644) added `raftProto`'s clause
  (`raftRespOk`), `leaseTTLBodyOk`, the client law `raftProto_resp_leaseInternal`, and `leaseProtoOk` at a
  `leaseTTLBodyOk` body. The handler discharges it.
- **Gap 1 checked: `Net/`'s `net/http` translates no `Client`.** Also, `roundTripperOk` takes only `reqCtxBg`, a
  `WithCancel(Background())` child, while `TimeToLiveHTTP`'s context is `WithTimeout` of the gRPC request's. So a
  bodied `TimeToLiveHTTP` would need a `Do` axiom, a widened transport law (new `rtctx` evidence) and the
  `ReadAll` strengthening: three trusted-text changes.
- **Decided** (coordinator-E, #89 7438548417): **the body-verified route**, gaps 1-2 as first planned:
  - `TimeToLiveHTTP` is translated with its body, with `Client.Do`'s path as far as it needs;
  - `roundTripperOk` is widened to the `ctxCauseOk` contexts, with new `rtctx` evidence;
  - `ReadAll` on a response body is strengthened.

  Each of the three trusted-text changes gets its exact text, a fresh `axiom` review and a Go check, all to
  coordinator-E before landing. The reason: Upamanyu's rule (#85 7436767608) is that the client *proves* it meets
  the handler's clause, which a per-function axiom would trust instead.
  - `RenewHTTP` (a per-function axiom today) follows the same route afterwards, or in the same stage if it shares
    most of the work.
- **Rejected** (kept for the record): one per-function axiom `leasehttp.TimeToLiveHTTP.wp_proof`, written
  like `leasehttp.RenewHTTP`'s, over the same context facts (`ctxDoneErr`, `http.netCtxOk`, `v3rpc.ctxCauseOk`),
  with the premise that the URL is `"http://"++h` with `httpProtoAt h (raftProto Rh)`. Its `err = nil` post is
  `leaseTimeToLive`'s follower arm.
  - Gaps 1 and 2 are dropped.
  - T1 becomes this axiom: its text, its Go check (a fake peer answering an empty 200, 404 or 408, and the timeout
    context) and the `axiom` review.
  - T3 translates `leaseTimeToLive`, `waitLeader` and `waitAppliedIndex` only.
  - Net trust: −1 axiom (the whole of `leaseTimeToLive`) −1 opaque, +1 narrower axiom (the HTTP call).

## Goal

Retire, together:
- the axiom `EtcdServer.leaseTimeToLive.wp_proof` (`Proof/.../etcdserver/EtcdServer__leaseTimeToLive.lean:29`);
- the opaque environment premise `leasePeersOk` (`Proof/.../etcdserver/LeaseRead.lean:152`).

`leasePeersOk` stands for "every peer URL answers `/leases/internal` with a well-formed reply". It appears in
`EtcdEnv.leasePeers` (dist's top-level statement), cluster3's start, the lease examples' `Main`/`run` specs, v3rpc
and `etcdstart`.

The route is the principle in its mirror form: the client side proves what the server side assumes.
- **Server side:** the peers' HTTP protocol `raftProto` gains a `/leases/internal` body clause, which the peer
  lease handler (`leaseHandler.ServeHTTP`, proved on #85) discharges where it writes its `200`.
- **Client side:** a cluster-invariant law says every member's peer URLs are addresses of that protocol. It holds
  at boot, `applyConfChange` keeps it, and `MemberAdd` takes it on the request's URLs.
- **Then:** `TimeToLiveHTTP` and `leaseTimeToLive` are proved with their bodies.

The counterexample the clause excludes is `issues/etcd-leasehttp-timetolive-nil-response-panic.md`: a `200` with an
empty or foreign body decodes to a message whose `LeaseTimeToLiveResponse` is nil, and `TimeToLiveHTTP`
dereferences it (`http.go` L270-276). Its sibling is `issues/etcd-leasehttp-timetolive-nil-header-panic.md`.
Between etcd members it cannot happen; with a proxy or a stray endpoint in the member list it can. The cluster law
is what names that environment assumption precisely, in place of the opaque.

## What exists (mapped 2026-12-05)

- **Go** (`.lake/goose/etcd/server`):
  - `leaseTimeToLive`, `v3_server.go:637-697`:
    - leader path: `waitAppliedIndex`, the lessor's `Lookup`/`Remaining`/`TTL`/`Keys`/`Demoted`;
    - follower path: `context.WithTimeout`, then a loop of `waitLeader` and, for each of the leader's
      `PeerURLs`, `TimeToLiveHTTP(cctx, …, url+"/leases/internal", s.peerRt)` with `errors.Is` on the error;
    - finally `cctx.Err()`.
  - `waitLeader` (:818) and `waitAppliedIndex` (:459).
  - `TimeToLiveHTTP`, `lease/leasehttp/http.go:223-278`, and `readResponse` (:285-299).
- **Translation status:**
  - `leaseTimeToLive`, `waitLeader` and `waitAppliedIndex` are names only (`goose_etcd/etcdserver.toml:144-146`);
  - `TimeToLiveHTTP`, `RenewHTTP` and `readResponse` are names only or absent (`lease/leasehttp.toml`).
- **Callee specs that exist:**
  - `http.NewRequest`, `Header.Set`, `WithContext`, `io.LimitReader`, the response-body reads and closes;
  - `httputil.GracefulClose`, `fmt.Errorf`(`%w`), `errors.Is`;
  - `proto.MarshalPb`/`UnmarshalPb` with the `LeaseInternalRequest`/`LeaseInternalResponse` instances
    (`EtcdPb.pbLeaseIntRespC`, codec laws linked);
  - `RaftCluster.Member`; the lessor's read API (`srvLessorRd`).
- **The peers' protocol:** `raftProto Rh` (`api/rafthttp/Stream.lean:580`).
  - Its `resp` has a body clause only for `GET /members` (`membersBodyOk`).
  - The lease handler's obligation `leaseProtoOk` (`lease/leasehttp/Defs.lean:58`) admits its statuses "at any
    body".
  - Peer addresses get it at the dist start (`peerAddrG`, `S5Interim.lean:71`, produced by `ClusterStartD.lean:227`
    for every member's peer address, at the static per-run directory `dirD d`).
- **Membership:**
  - static after boot (`ccApplyOk`, `SrvRaftLog.lean:491`: an `AddNode` only of a node already in raft's
    configuration, no `RemoveNode`);
  - the added member's peer URLs come from the conf change's context JSON (`ccMemberAt`, `InvRest.lean:270`);
  - the runtime cluster is `isRaftClusterG c RM` (`api/membership/Defs.lean:308`), its lock invariant holding the
    members' map with `.peerURLs`;
  - `RaftCluster.Member`'s post says nothing of the returned `PeerURLs`.

## Gaps, and the decisions they need

1. **`(*http.Client).Do` has no spec.**
   - Only the transport's `RoundTrip` is specified (`http.roundTripperOk H rt`, `Boundary.lean:962`), and it takes
     the request at a background context (`reqCtxBg r`).
   - Proposal: one new law of our HTTP boundary (`Proof/net/http`), `ClientDoRT_spec`, for a client whose
     `CheckRedirect` returns `ErrUseLastResponse` and whose `Transport` is `roundTripperOk H`:
     - at a request whose context is `isContext ctx` (cancellable), `Do` either returns the transport's response,
       with `RoundTrip`'s post;
     - or it returns an error `*url.Error` (with `Unwrap`), the request's cause when the context is done.
   - It is a trust-boundary axiom (Go's `Client.Do` is net/http's: redirects, timeouts and cookies, out of reach of
     translation). It goes through the `axiom` skill's review before landing. Its Go evidence is a test in the
     net/http examples package: redirect statuses returned as is, a cancelled context giving `*url.Error`.
   - `RenewHTTP` can later use the same law.
2. **`io.ReadAll` on a response body gives no fact tying the bytes to the protocol** (`ReadAll_resp_spec`,
   `Boundary.lean:1396`).
   - Only the single-`Read` law gives a prefix of a body `w` with `□ P.resp R γk st w`, and a prefix fact cannot
     exclude the empty body.
   - Proposal: a law "reading to EOF returns the whole body". When `ReadAll` returns `err = nil`, the bytes are a
     `w` with `□ P.resp R γk st w`. It is stated over `io.LimitReader` too: with `n` bytes allowed and fewer than
     `n` read, the bytes are the whole `w`.
   - This is a strengthening of the existing axiom's post: trusted text, reviewed as above.
   - Evidence: Go's `Response.Body` reads the message body exactly, with EOF at its end (RFC 9112 §6), for both a
     `Content-Length` and a chunked body.
3. **`raftProto`'s `/leases/internal` body clause.**
   - Add the conjunct: `R.meth = POST ∧ R.path = "/leases/internal" ∧ st = 200 → leaseTTLBodyOk w`.
   - `leaseTTLBodyOk w` says that `w` decodes, by `UnmarshalPb` at `pbLeaseIntRespC`, to a message whose
     `LeaseTimeToLiveResponse` is set, with its `Header` set.
   - `leaseProtoOk`'s "at any body" becomes "at the body the handler writes"; the handler's proof shows it at its
     `200` (it writes `MarshalPb` of a response with both fields set, and the codec's round trip gives the decode).
   - It changes the text of `raftProto`, which is trusted-visible through `peerAddrG` in the dist statement's start
     law. So: ledger entry and before/after first.
   - Sites restating `resp`'s shape (mechanical): `Stream.lean` `raftProto_srvOk`, `raftProto_resp_of'` (×4),
     `raftProto_resp_members`; `TransportHandler.lean:419`; `PeerHandlerDefs.lean:112`; `leasehttp/Defs.lean:170`.
4. **The cluster law.**
   - Define `peerUrlsProto Rh us`: every `u ∈ us` is `"http://"++h` for an `h` with
     `httpProtoAt h (raftProto Rh)` (proxy condition included).
   - Its home is the runtime cluster's side condition: `isRaftClusterG c RM`'s `RcSide`, every member of `mem`
     satisfies it.
   - **Boot:** a boot member's URLs are `dirD d id` (`memberRO`'s `us = dir v.ID'`), and `peerAddrG` gives the
     protocol (the dist start). In-process starts get it from their own start lemma. Hosts are loopback literals,
     so `proxyOk` holds.
   - **`applyConfChange`:** the added member's URLs are its context's. `ccApplyOk` gains, through the applied
     proposal's bag, the law of `ccMemberOf m.context`'s URLs. The proposer is `configureCcOk`, reached from
     `AddMember`, whose spec takes `peerUrlsProto` on the request's `PeerURLs`. That premise is new and
     caller-visible: ledger, and the clients that call `MemberAdd` (none of today's dist programs) checked.
   - **`RaftCluster.Member`'s post** gains `peerUrlsProto` of the returned URLs (from the lock invariant).
   - `leaseTimeToLive`'s spec gains the cluster resource it reads (`srvClusterAddr s ↦□ c ∗ isRaftClusterG c RM`,
     as `InvNet.lean:46` does).
5. **The removal of `leasePeersOk`** is a statement change:
   - `EtcdEnv` loses its fifth field (`TopLevelDefs.lean:288`), and `PremiseWitness`'s `etcdEnv_iff`/`etcdEnv_of`
     change with it;
   - cluster3's `StartMember`/`StartCluster`, the lease examples' `Main`/`run` and v3rpc/etcdstart's lease files
     drop the premise;
   - `TestLeasePeersOk` (`leasecatchup_premises_test.go:395`) retires or becomes the cluster law's Go evidence.
   - A narrowing, so it needs Upamanyu's (coordinator-E's) OK as a top-level text change.

## Stages (each ends with a green build and the gates)

- **T0, this plan.** Review on #89; decisions 1-5 above.
- **T1, the HTTP boundary laws** (gaps 1-2): the two laws' texts, their Go examples, the `axiom` review;
  `ClientDoRT_spec` and the `ReadAll` strengthening. No user yet. About one session.
- **T2, the body clause** (gap 3): `leaseTTLBodyOk`, `raftProto`'s conjunct, `leaseProtoOk` restated, and
  `leaseHandler.ServeHTTP`'s `200` re-proved at it. One to two sessions.
- **T3, translate:** `TimeToLiveHTTP`, `readResponse`, `maxLeaseHTTPResponseSize`, `leaseTimeToLive`,
  `waitLeader`, `waitAppliedIndex` with their bodies (`etc/goose.py --project etcd`), then prove `TimeToLiveHTTP`
  and `readResponse` over T1-T2. One session.
- **T4, the cluster law** (gap 4): `peerUrlsProto` in `RcSide`, boot, `applyConfChange`, `AddMember`'s premise and
  `RaftCluster.Member`'s post. The riskiest stage: it threads through the conf-change bag. Two sessions.
- **T5, prove `leaseTimeToLive`,** with `waitLeader`/`waitAppliedIndex`:
  - the leader path over the lessor's read API (the spec's TTL clause, `leaseTTLRow`, unchanged);
  - the follower path over T3-T4.

  The axiom is removed and `Link` regenerated. One to two sessions.
- **T6, retire `leasePeersOk`** (gap 5): the premise dropped from every statement, the TCB baseline and
  collections (`server`, `v3rpc`, `etcd-dist`, `k8s-dist`), PremiseWitness and the Go test. One session.
  (#89 7439512974, 2026-12-05) With it go #84 part 2's interim axioms `etcd_putget_dist.leasePeersOk_holds`
  and `etcd_putgetk_dist.leasePeersOk_holds` and `EtcdEnv.leasePeers`; their Go tests
  (`examples/etcd/dist/{putget,putgetk}/leasepeers_test.go`: refused, or a 404 on every member pair) are
  where proving the deployments' case starts.

Net trust:
- removed: one axiom (`leaseTimeToLive.wp_proof`) and one opaque (`leasePeersOk`);
- added: one generic boundary axiom (`Client.Do`), and one axiom's post strengthened (`ReadAll` to EOF).

What the opaque assumed becomes a stated, checkable cluster law.

## Risks

- **T4.** The conf-change bag must carry the URL law from `AddMember` through raft to `applyConfChange`. If the bag
  cannot carry ghost knowledge (today `configureCcOk` passes the context as bytes only), the fallback is a
  persistent registry of proposed contexts (`ccCtxProto`), written by the proposer and read at apply.
- **`proxyOk` at non-loopback hosts.** The dist deployment's hosts are literals, but an in-process example with a
  host name needs `noProxyEnv`, which its start gives or does not.
- **The leader path's TTL claim** is already in the spec, under `leaseTTLRow`. If proving it needs more of the
  lessor than `srvLessorRd` gives, it stays the axiom's one remaining clause (split, flagged) rather than block T6.

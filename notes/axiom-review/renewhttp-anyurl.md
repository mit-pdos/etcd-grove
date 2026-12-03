# Review: `leasehttp.RenewHTTP` posts to any URL, and `bootstrap`'s `/members` (2026-12-03, #84)

**Targets.**
- `axiom leasehttp.RenewHTTP.wp_proof`. Statement: `Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/RenewHTTP.lean:120`.
- `axiom bootstrap.wp_proof_dist`. Statement: `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapDist.lean:57`.
- Both read with the HTTP boundary (`Proof/net/http/{Boundary,Axioms}.lean`), on `lean` at `159e59cd9d`.
- Requested by the #84 plan (`notes/net-http-multimachine-plan.md` §5.4, attacks 5 and 7) before the multi-machine
  axiom set (`notes/net-http-multimachine-axioms.md`). It was done with the `axiom` skill by the #84 worker
  (session 94365971).

## 1. `RenewHTTP`: CONFIRMED unsound today (single-process)

**The hole is on the server side, not in the reply.**
- `RenewHTTP.spec`'s post says nothing of the TTL or the reply, so a client-side attack gets nothing.
- `Serve_ok` (`Axioms.lean:102`) runs a handler proved under `handlerOk` (`Boundary.lean:901`), which gives the
  handler `□ (H.proto a).req R γk` of every request it receives at `a`.
- `RenewHTTP` sends `POST <url>` with the one header `Content-Type: application/protobuf`, to any URL, with no
  `httpProtoAt` premise.
- So a request reaches a handler whose protocol excludes it, and the handler's proof may rely on the exclusion.

**Go counterexample** (one process; `renewcx.go`, `renewcx_test.go`; go1.27.3, etcd at the pin; panics 6 of 6 runs).
- Address `HAddr` is served by `http.Serve` with a handler whose protocol says every request is a `GET`. Its
  goroutine panics on any other method, which its proof rules out by `□ P.req`.
- A gRPC server's `Echo` handler calls `leasehttp.RenewHTTP(ctx, 1, "http://HAddr/leases", &http.Transport{})`.
  `RenewHTTP`'s premise `v3rpc.ctxCauseOk ctx` is met only by gRPC run contexts.
- The program dials its own gRPC server and calls `Echo`. `RenewHTTP` sends `POST /leases`, and the handler's
  goroutine panics.
- The test is at `/home/ubuntu/.claude-E/jobs/94365971/tmp/renewcx/` (not yet in the repository). It goes to
  `examples/axiomcx/renewhttpanyurl/` with the fix.

**Lean derivation (sketch, not built).**
1. `goose_adequacy_start` (`Proof/runtime/Start.lean:240`) with `As = [GAddr, HAddr]`: `startRights`' `addrClaim`
   and `httpProtoFree`, `netAddrFrees_start`.
2. `reserveAddr HAddr P` with `P.req R _ := ⌜R.meth = GET⌝`; `P.srvOk` holds (any `resp` at `srvStatuses`, `rhdr`
   anything).
3. `net.Listen.specHttp` (`httpAddrFree HAddr`), then `register`, then `Serve_ok ⟨fun _ => P⟩`.
4. `handlerOk`: the handler's `if m != "GET"` is refuted by `□ P.req`, so the forked goroutine does not panic.
5. The gRPC side: `NewServer`/`RegisterService`/`Serve`'s specs, the `Echo` method's run through `grpcRunOkMd`,
   whose context gives `ctxCauseOk` (`ctxCauseOk_of_runCtx`), `ctxDoneErr` and `netCtxOk`.
6. `RenewHTTP.wp_proof` at that context, `url = "http://HAddr/leases"`, `rt` a fresh `&http.Transport{}`.

No etcd axiom beyond `RenewHTTP` is used.

**Why the closed theorem's premise does not exclude it.**
- `addrsUnclaimed` (`Start.lean:192`) part (b) admits requests "sent through operations … specified at a trust
  boundary", and lists leasehttp's forwarded `POST /leases`.
- Its next sentence, "those reach no handler whose protocol needs knowledge", is an argument about etcd's
  `RaftHandler` mux, which answers `/leases` with `404`. It is false of a program in general.

**Effect.**
- Today it is a hole in the boundary's axiom set. A top-level result is affected only if its deployment registers a
  protocol whose `req` excludes a lease `POST`.
- etcd's deployments register `raftProto`, whose premises fire on `POST /raft` and `POST /raft/snapshot`. A
  `RenewHTTP` aimed at those paths of a peer would reach them. Whether any etcd caller can aim it there is not
  settled here (`EtcdServer.LeaseRenew` posts to the leader's peer URLs plus `/leases`).
- Under the #84 design (G1) every `httpProtoAtG` is global, so the hole carries into the distributed line with no
  premise. #84 closes it.

**A variant found while drafting the axiom set (not tested in Go).**
- A `RenewHTTP` to `/raft/snapshot` is a `POST` there.
- `raftProto.streamed` (`snapStreamed`, `rafthttp/Stream.lean:444`) then hands the handler `reqBody`'s streamed
  branch, with `snapSReq`'s deposit, for a body `RenewHTTP` sent fixed.
- Same root cause; the interim fix below covers it.

**Fixes.**
- **Interim** (keeps `RenewHTTP.spec`'s text): a protocol-level clause, checked where a protocol is set, like
  `srvOk`. Every registered `P` admits the names-only clients' requests at any path:
  `∀ R γk, R.meth = POST ∧ R.hdr = [(Content-Type, application/protobuf)] → ¬ P.streamed R ∧ ⊢ P.req R γk`.
  - It also covers `TimeToLiveHTTP` and the promote client.
  - `raftProto` does not meet it yet. Its pipeline and snapshot premises, and `streamed`, must become conditional
    on the `X-Etcd-Cluster-ID` header, which rafthttp's senders always set and its handlers check first (`412`
    without it).
- **Proper:** `RenewHTTP` takes `httpProtoAt host P ∗ □ (lease request → P.req)`. It is blocked by
  `notes/etcd-dist-plan.md` §17.3: the callers do not hold the leader's peer URLs as protocol facts.
- **Choice:** Upamanyu, with the axiom set (`notes/net-http-multimachine-axioms.md` §1.6, O-1). The review
  recommends the interim fix now.

**Records.** Coordinator-E adds the `nonissues/` entry separately. A row in `notes/audit.md` goes in with the fix
(coordinator-E, #84 7395636778, answer 6).

## 2. `bootstrap.wp_proof_dist` and `/members`: sound today, unsound under the plan's first restatement

**Today: sound.**
- `bootRTOk` (`S5Interim.lean:131`) gives `httpAddrAt γ pid a`, the opaque `httpPeerSvc`, whose acceptor is only
  `PeerServe_dist`'s etcd peer handler. So every `GET /members` answer is etcd's `cluster.Members()` JSON, never
  with a `null` element.
- `noProxyEnv` excludes a proxy.

**A `200` is not unconstrained under `raftProto`** (correcting the plan's attack 7).
- `raftProto.resp` (`rafthttp/Stream.lean:482`) requires `streamResp` for every `200` off the prober's path. So no
  handler meeting `raftProto` answers `/members` with `200` and a body.
- The same constraint means etcd's real `peerMembersHandler`, the leasehttp handlers and `/version` cannot meet
  `raftProto` as it stands. `NewPeerHandler_dist` restated to a `handlerOk` post needs the `200` clause narrowed
  (e.g. to `GET` under `streamPfx`). That goes to the handlers issue.

**But the status does not matter to `bootstrap`.**
- `getClusterFromRemotePeers` (`cluster_util.go:69-121`) never reads `StatusCode`.
- A peer answering `404` with `X-Etcd-Cluster-ID` and body `[null]` meets `raftProto`: a non-`/raft` path, a
  non-`200`, non-`410` status, any bytes, headers only `verHdrOk`.
- That answer crashes `membership.NewClusterFromMembers` (`cluster.go:101`, a nil `*Member`).
- Go test: `/home/ubuntu/.claude-E/jobs/94365971/tmp/renewcx/bootnull/null404_test.go` (`TestNull404AtPeer`,
  beside the copy of `examples/axiomcx/bootstrapdist`'s helpers).

**So a G1 `bootRTOk` of `httpProtoAt a (raftProto …)` alone would be unsound.** Narrowing `bootstrap.wp_proof_dist`
so it does not rely on the answers (coordinator-E's answer 3) cannot be done by narrowing alone: Go panics on an
answer `raftProto` admits.

**Fixes:**
- (A) The smallest: a `/members` clause in `raftProto.resp` keyed on path and method, not status. For `GET /members`
  and `st ∉ srvStatuses`, the body does not decode as `[]*Member`, or decodes to a list with no `null`.
  `bootRTOk` then asks for a protocol with the clause. It also needs `mux_handlerOk_spec`'s `404` obligation stated
  at the mux's actual body.
- (B) Keep `bootRTOk` on an opaque members-specific fact. Under G1 nothing ties such a fact to who serves the
  address.

Upamanyu chooses (`notes/net-http-multimachine-axioms.md` §1.8, O-2). The observation that bootstrap decodes
`/members` whatever the status extends `nonissues/etcd-bootstrap-members-null-panic.md` (it needs a non-etcd peer).

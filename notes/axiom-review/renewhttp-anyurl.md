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
- The test is `examples/axiomcx/renewhttpanyurl/` (`TestMainPanics`; added with the fix, section 3).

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

## 3. The interim fix (2026-12-03, branch `renewhttp-fix/2026-12-03`; approved by coordinator-E, #84 7395739127)

Option (ii) of section 1, with the request shape widened to every names-only client and to `GET`.

**The clause** (`Proof/net/http/Boundary.lean`):
```lean
def namesOnlyHdrKeys : List GoString := [go!"Content-Type", go!"Authorization"]
def namesOnlyReq (R : HReq) : Prop :=
  (R.meth = go!"POST" ∨ R.meth = go!"GET") ∧ ∀ kv ∈ R.hdr, kv.1 ∈ namesOnlyHdrKeys
def Proto.namesOnlyOk (P : Proto GF) : Prop :=
  ∀ R, namesOnlyReq R → ¬ P.streamed R ∧ ∀ γk, ⊢ P.req R γk
```
- The shapes, from the Go source at the etcd pin: `RenewHTTP` and `TimeToLiveHTTP` (`server/lease/leasehttp/http.go:185-190,
  236-240`) send `POST` with `Content-Type: application/protobuf`; `promoteMemberHTTP` (`server/etcdserver/cluster_util.go:305-319`,
  any URL in `promoteHTTPOk`) sends `POST` with no header or `Authorization`; bootstrap's `/members` and `/version`
  (`cc.Get`, `cluster_util.go:82,258,398`) send `GET` with none. `HReq.hdr` is the header map the client set (the keys
  Go's transport adds, `reqTpKeys`, are not in it), so a list of keys among the two covers all of them. Section 1's
  draft (`R.hdr = [(Content-Type, application/protobuf)]`) is the `RenewHTTP` case.
- `¬ P.streamed R`: the variant of section 1 (a fixed body sent to a streamed path).

**`reserve`** (`Proof/net/http/Axioms.lean`), the axiom claiming less:
```lean
-- before
axiom reserve (a : GoString) (P : Proto GF) (hP : P.srvOk) :
  ⊢ httpAddrNet (hG := hG) a -∗ httpProtoFree (GF := GF) a ==∗ httpProtoAt a P ∗ httpProtoOwn a P
-- after
axiom reserve (a : GoString) (P : Proto GF) (hP : P.srvOk) (hN : P.namesOnlyOk) :
  ⊢ httpAddrNet (hG := hG) a -∗ httpProtoFree (GF := GF) a ==∗ httpProtoAt a P ∗ httpProtoOwn a P
```
The theorem `reserveAddr` takes `hN` too; its callers (`rafthttp/TransportState.lean`, `etcdstart/AllocN.lean`) pass
`raftProto_namesOnlyOk`.

**`raftProto`** (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/Stream.lean`): its three premises and
`streamed` are of requests carrying a cluster id, `clusterHdrOk hs := http.hdrGet hs "X-Etcd-Cluster-ID" ≠ ""`:
```lean
-- before
req R γk := (⌜R.meth = POST ∧ R.path = /raft⌝ → pipeReq Rh R γk) ∗
  (⌜R.meth = GET ∧ streamPfx <+: R.path⌝ → streamReq Rh R γk) ∗ (⌜R.meth = POST ∧ R.path = snapPath⌝ → snapReq Rh R γk)
streamed R := R.meth = POST ∧ R.path = snapPath
-- after
req R γk := (⌜R.meth = POST ∧ R.path = /raft ∧ clusterHdrOk R.hdr⌝ → pipeReq Rh R γk) ∗
  (⌜R.meth = GET ∧ streamPfx <+: R.path ∧ clusterHdrOk R.hdr⌝ → streamReq Rh R γk) ∗
  (⌜R.meth = POST ∧ R.path = snapPath ∧ clusterHdrOk R.hdr⌝ → snapReq Rh R γk)
streamed R := R.meth = POST ∧ R.path = snapPath ∧ clusterHdrOk R.hdr
```
- `raftProto_namesOnlyOk`: a names-only request has no `X-Etcd-Cluster-ID` key, so no premise and not `streamed` applies.
- The handlers (pipeline, snapshot, stream) use the premises only after `checkClusterCompatibilityFromHeader` returns
  `nil`, which happens only when `X-Etcd-Cluster-ID` is the cluster's id (`http.go:511`); its spec now says so
  (`nil ∧ hdrGet hs "X-Etcd-Cluster-ID" = types.idStr cid`), and `clusterHdrOk_of_check` carries that back to the
  client's headers through `reqHdrView`. The stream handler's proof now takes the stream request's facts after the
  check (it took them before).
- The senders: `createPostRequest`'s spec also returns `X-Etcd-Cluster-ID = idStr cid` (it sets it, `util.go:77`),
  which `snapshotSender.send` uses to show its request `streamed`; the pipeline's and the stream reader's proofs
  are unchanged but for the projections.

**Still open: the proper fix** (option (i)): `RenewHTTP` (and the other names-only clients) taking `httpProtoAt host
P` and the request's admission by `P`, so that a protocol need not admit them everywhere. Blocked by
`notes/etcd-dist-plan.md` §17.3. The interim clause narrows what a protocol may exclude: no registered protocol may
rely on a request's method and path alone where a names-only client could send.

**Not covered here.** The distributed line's interim `http_addr_set` (`S5Interim.lean`, a theorem over `addr_set_proto`)
sets an address's net protocols to the opaque `httpPeerSvc`, not an `http.Proto`, so neither `srvOk` nor this clause
applies; whatever its acceptor (`PeerServe_dist`) is promised rests on that opacity. The #84 axiom set removes it
(`notes/net-http-multimachine-axioms.md` §1.7) in favour of `raftProto` itself, which then meets the clause.

(2026-12-04) A further request every protocol must admit, grpc's HTTP/2 preface (`PRI`), sent by real grpc at `DialContext` to any address: `notes/axiom-review/grpc-preface-anyaddr.md` (F2: `namesOnlyReq` admits a `PRI`).

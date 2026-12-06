# `peerMemberPromoteHandler.ServeHTTP.wp_proofRaft` (#85 S5, draft interim axiom): independent review

**Verdict: survives (2026-12-05), beyond the known gap it records.** Reviewer independent of the author (the #85
lead's S5 axiom, h33), `axiom` skill, at branch `i85-rax/2026-12-05` `689af47a18`. No counterexample program: every
attack outside the recorded gap ended at Go code that does not panic and answers inside `raftProto`; the only
false claim found is the gap itself (a promotion reaching the leader's `configure`), which the brief excludes.

## Reviewed

- `etcdhttp.peerMemberPromoteHandler.ServeHTTP.specRaft`,
  `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/peerMemberPromoteHandler__ServeHTTPRaft.lean`;
- `axiom etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft`, the Proof file of the same name;
- its consumer `etcdhttp.promoteRouteOk_of_specRaft` (`RouteAxCheck.lean`), and, for comparison,
  `etcd_dist.NewPeerHandler_dist.spec`/`.wp_proof` (`.../examples/etcd/dist/NewPeerHandlerDist.lean`).
- Go: fork `upamanyus/etcd` `d60ae05` (`.lake/go-src/etcd`): `server/etcdserver/api/etcdhttp/peer.go:94-100,
  125-174`, `utils.go:28-98` (`allowMethod`, `writeError`), `server.go:1398-1417, 1496-1640, 1792-1829`,
  `v3_server.go:459-469, 818-836, 1239-1249`, `cluster_util.go:295-360`, `membership/cluster.go:121`,
  `auth/store.go:921-958, 1078-1106`; raft `status.go:29`.

## The claim, in plain words

For a handler struct `hl ↦□ hv` whose `server` is the started member `sp`, whose `cluster` is `sp`'s cluster `cl`
(`srvClusterAddr sp ↦□ cl`) and whose `lg` is a zap logger, for every request `R` to the member's peer address that
the mux (any pattern list `pats`) routes to `/members/promote/`, with handlerOk's per-request premises verbatim
(`reqAt`, `□ req`, `reqTicketOnce`, `reqBody`, a fresh `respWriter`, empty `respHdrs`, an `http.Flusher`) and
`peerReqRes γn τ` lent: `ServeHTTP` returns `peerReqRes γn τ` and `handlerDone` (a committed writer, or a panic value
with the writer uncommitted). Through the writer, every answer it commits must satisfy `raftProto.resp` and `rhdr`;
through the persistent member facts, the member's invariants must survive what it does.

At the promote paths `raftProto` asks only `st ≠ 410` (`raftRespOk`: the `/raft`, snapshot, `GET /members` and
`POST /leases/internal` clauses do not apply, since `muxRoute pats R = some "/members/promote/"` needs
`patMatches "/members/promote/" R.path`) and `verHdrOk` (no `X-Server-Version`, or a valid one); `req` asks nothing
(its three clauses are of `/raft`, the stream prefix and the snapshot path).

## Narrower than the whole-handler axiom's claim for this route?

Yes, semantically (not derivable in Lean: the mux is opaque, `muxOwn`). Precisely:

| | `NewPeerHandler_dist` (via `handlerOk`) | `specRaft` |
|---|---|---|
| member facts | `srvNetMember`, `isServerReqM`, `zapLoggerOk lg`, all persistent | the same, plus `isPkgInit etcdhttp`, `srvClusterAddr sp ↦□ cl`, `hl ↦□ hv` (all true of the handler `newPeerMemberPromoteHandler(lg, s)` builds: `s.Cluster()` is `s.cluster`, the struct is never written) |
| requests | every `R` at `pa` the network delivers | those the mux routes to the promote pattern (a subset) |
| per-request premises | `reqAt` … `Flusher`, `peerReqRes` | verbatim the same |
| post | `Rs ∗ handlerDone` | the same |

The free `pats` adds nothing: Go's `ServeHTTP` reads only the struct's fields and `r`, and on any `R` with
`R.path` under the prefix (clean, or a `CONNECT`) it runs the same code whatever routed it. The free `hl`/`hv` adds
nothing either: the type is unexported, only `newPeerMemberPromoteHandler` allocates one, and the axiom fixes every
field `ServeHTTP` reads. So on this route it claims nothing the whole-handler axiom did not, and on the other routes
nothing at all.

## Attacks tried (outside the gap)

1. **Wrong method** (any, `CONNECT` included, whose path the mux does not clean): `allowMethod` sets `Allow: POST`
   and `http.Error(…, 405)`. Committed, `405 ≠ 410`, headers `respHdrsOk`. No panic.
2. **`h.cluster.ID()`**: `(*RaftCluster).ID` is `return c.cid` (`cluster.go:121`), `cl` non-nil (`isRaftCluster`
   at `srvClusterAddr` in `isServerReqM`'s fields, agreeing with the premise's `↦□`); `types.ID.String` is a hex
   `FormatUint`, a valid header value. Unlocked read of `cid`: a race at most, set before serving.
3. **Bad path / bad id**: path not under the prefix cannot be routed here, but the code answers `400` anyway;
   `ParseUint` failure (empty, non-decimal, overflow, arbitrary bytes) gives `404` with the id echoed in the body.
   No panic.
4. **`Authorization` header**: `metadata.New` of one key; `AuthInfoFromCtx` reads `ts[0]` of a one-element list
   (`store.go:1097`); invalid token → `ErrInvalidAuthToken` → `writeError`'s default `500`; no token → `ErrUserEmpty`
   (auth on) → `500`; non-root → `ErrPermissionDenied` → `500`. `AuthInfoFromTLS` on the HTTP context finds no peer
   and returns `nil`. No panic. (`s.authStore == nil` cannot hold of a started member.)
5. **Leader, id not tracked by raft**: `isLearnerReady` → `ErrIDNotFound` → `404`, nothing proposed.
   `rs.Progress[leaderID]` is a value map (`status.go:29`): no nil dereference; a zero `leaderMatch` gives a float
   `NaN`/`Inf`, not a panic.
6. **Leader, tracked id not ready / strict check fails**: `ErrLearnerNotReady` → `412`; `ErrNotEnoughStartedMembers`
   → `writeError`'s inner case, then the same `500` (the inner switch only chooses the log line). Nothing proposed.
7. **`waitAppliedIndex` timeout / server stopping**: `ErrTimeoutWaitAppliedIndex`, `ErrStopped` → `500`.
8. **Follower (`ErrNotLeader`)**: `waitLeader` (no leader: waits, `ErrNoLeader`/`ErrStopped`; no peer URL:
   `ErrNoLeader`), then `promoteMemberHTTP` to each leader URL: `NewRequest` errors, `Do` errors, `ReadAll` errors,
   non-`200` statuses all become errors; `408` → `ErrTimeout`; `412`/`404` map to the three sentinel errors
   (`412`/`404` here); others → `500`; deadline → `ErrTimeout`/`ErrCanceled` → `500`. The forwarded request has no
   `X-Etcd-Cluster-ID`, so `raftProto.req` asks nothing of it. A follower's `200` needs the leader's `200`, which only
   `configure`'s success makes: inside the gap (forwarding reaches the leader). A self-forward (stale leader view)
   recurses into this same handler: no panic.
9. **`writeError`'s `*v2error.Error`/`*httptypes.HTTPError` arms**: no error `PromoteMember` returns outside
   `configure` is of either type (auth sentinels, `errors.New`s, `fmt.Errorf`, `*url.Error`, JSON errors); and even
   their statuses would have to be `410` to break `raftProto`.
10. **Uncommitted writer on a normal return** (`handlerDone` asks a committed one): every path writes a status
    (`http.Error`, `herr.WriteTo`, `WriteHeader(200)`); `writeError`'s `err == nil` return is unreachable here.
11. **Logger**: `zapLoggerOk` gives a non-nil no-op logger; `writeError` also checks `lg != nil`.
12. **Counted resources given out**: the post returns exactly `peerReqRes γn τ` and the writer it was lent; it
    makes no token, no `↦`, no ghost element. Nothing returned that was not taken.
13. **Cross-world** (`ctx-descs` rule): the left side has persistent cells (`srvClusterAddr sp ↦□ cl`,
    `hl ↦□ hv`) but also `srvNetMember`/`isServerReqM`/`reqAt`/`respWriter`, and the conclusion is a WP with no pure
    equation of an opaque function of a pointer: not applicable.
14. **Premises a caller cannot meet**: none; `promoteRouteOk_of_specRaft` meets every one from the mux assembly's
    persistent facts.

## The gap, and its exact extent

Everything that reaches `configure` (`server.go:1792`) is the recorded gap: `cc.Id = s.reqIDGen.Next()` (nonzero)
and `s.w.Register` violate `entryShape`/`entryWaitOk` (`peerserve-promote-confid.md`). `configure` is reached exactly
when a POST reaches a member that is raft leader at `isLearnerReady`, for an id in the leader's `Progress`, ready,
admitted by the auth check (admin, or auth off) and the strict check (also via a follower's forward). Wording: the
docstring says "a voter's" id; `Progress` holds learners too, but under the invariant no conf change other than
bootstrap's commits, so the membership stays the initial all-voter one and the wording is equivalent. If the
deployment ever admits `MemberAddAsLearner`, the docstring should say "an id the leader's raft tracks". Also inside
`configure` (so inside the gap): `lg.Panic("failed to configure")` on a `nil` trigger (`server.go:1805-1807`) and the
unbounded wait on `r.Context()` (no deadline). The post's `v.isPanic` arm would admit that panic in any case
(`Serve` recovers handler panics); the docstring's "no panic" is stronger than the statement, which is harmless.

## Observations (not refutations; for the retirement, option (b))

- **Resources the axiom absorbs.** The proved `EtcdServer.PromoteMember.spec` takes `E.RD`, `isServerReadM`,
  `srvPeerRt s`, `srvAuthAt s E`, an `isContext`, `promoteHTTPOk` and the `configureCcOk`/`mayPromoteOk` contracts;
  with auth on, `IsAdminPermitted` takes `as.beMu.RLock` and the backend read tx's `RLock` (`store.go:929, 947-953`),
  and the forward starts `http.Transport` goroutines and timers (`time.After`). The route lends only
  `peerReqRes γn τ` (no reader slot, no `threadTok`). So the axiom hides counted resources (reader slots, threads)
  inside the trust boundary, which `notes/bounds-plan.md` wants lent. Go only fails at 2^30 concurrent readers, so
  no test can show it; the whole-handler axiom hides the same. Proving the handler (option (b)) will need the
  route's `Rs` to lend `E.RD` (and a thread token), and `srvPeerRt`/`srvAuthAt`/`isServerReadM` derivable from the
  member facts, or the statement widened: a statement change for Upamanyu then.
- **Forward targets.** A follower forwards to the URLs of the member raft calls leader, read from the cluster's
  membership; the axiom relies, like the whole-handler one, on those being members' addresses of the same network.

## What was not tried

No Go test or Lean counterexample was written (no gap outside the recorded one survived source reading); claims 1-11
are argued from the pinned source, not measured. The `encoding/json` model's decoding of a forwarded `200` body (the
`membersElemsOk` concern of `/members`) was not examined, because a `200` there is inside the gap.

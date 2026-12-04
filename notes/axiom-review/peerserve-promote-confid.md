# `PeerServe_dist`'s promote route: a forged promotion's conf change breaks the KV invariant (2026-12-04, #85)

**Status: open finding, reported on #85.** Found by the #85 lead's R2 spike (proving `/members/promote/`), read at
`lean` `2914b48601`. A bug in our own axiom's justification, so recorded here, not in `issues/`: no Go panic
follows.

## The claim

`etcd_dist.PeerServe_dist.wp_proof` (`Proof/.../examples/etcd/dist/PeerServeDist.lean`, in `etc/tcb-baseline.txt`
and the `etcd-dist`/`k8s-dist` collections) argues (route B, 2026-11-25) that a names-only `POST` to
`/members/promote/<id>` (which `leasehttp.RenewHTTP` and `promoteHTTPOk` allow to any URL, `etcd-dist-plan.md` §17.3)
is harmless: on the leader, for a voter's id, `isLearnerReady` passes and `configure` proposes an `AddNode` with
`IsPromote`, "which the committed log's policy admits (`ccApplyOk`'s second disjunct) and which changes nothing",
and "Go's `configure` registers a waiter at that change's id, which no proved code observes (the server's invariant
gives a committed conf change's id no waiter, `reqWaitNone`)".

## Why it is false of the invariant

- `configure` sets `cc.Id = new(s.reqIDGen.Next())` (`server/etcdserver/server.go:1794` at `d60ae05`), and the
  generator's ids are never `0` (member id prefix).
- The KV invariant keeps every committed entry's shape: `kvWork` → `logShape` → `entryShape`
  (`Proof/go_etcd_io/etcd/server/v3/etcdserver/WorkloadDefs.lean:357-360`) requires **a conf change's id to be `0`**
  (`ccIdOf m.data = W64 0`, "raft's bootstrap's").
- `entryWaitOk`'s conf branch requires `reqWaitNone` at that id (`InvRequest.lean:2730-2738`), but `configure`
  registered a waiter there (`s.w.Register(cc.GetId())`, `server.go:1795`).

So a run in which the leader's promote handler serves such a request commits an entry the invariant excludes. The
route-B review checked `ccApplyOk` (the configuration policy), not the entry's id or its waiter.

## Effect

- **No Go panic found:** the apply's `Trigger` (`server.go:1968`) hands the waiter the `confChangeResponse` it
  expects; `lg.Panic("failed to configure")` needs a nil `Trigger` at a conf id, which only `configure` itself does
  after it stops receiving; `x.(*confChangeResponse)` needs a normal entry's id to collide with it (the generator
  rules it out).
- **But the axiom's triple holds the shared invariants, and Go breaks one**, so the axiom is not true of Go as
  stated: it is a soundness gap, not just a docstring error. Reachable by a program proved under the axioms
  (`RenewHTTP` to `http://<leader peer>/members/promote/<voter id>`).
- **It carries over to #84's restatement:** once `PeerServe_dist` is a theorem from `Serve_ok` and
  `NewPeerHandler_dist`'s `handlerOk` post, the same claim sits in `NewPeerHandler_dist` (the promote handler meets
  `handlerOk` under the invariants), and #85 cannot prove it for the promote handler without changing the invariant.

## Fixes (for coordinator-E / Upamanyu)

1. **Prove it (membership plan's stage M7, `notes/membership-plan.md:288`, about 10-15 session-days):** a
   conf-change proposal clause in `raftPropose` (S1); `entryShape`'s conf clause "id `0`, or claimed as a conf
   change", `entryWaitOk` and the registration condition with a conf-change case (`confChangeResponse` plus
   `raftAdvanceC`'s receive right), disjoint from request ids (S2, the core); `configure`, `isLearnerReady`,
   `mayPromoteMember` translated and proved (S3-S7). This is #85's promote row.
2. **Keep promotions away from peer addresses:** close §17.3's hole (2) (`RenewHTTP`/`promoteHTTPOk` take the
   target's protocol) and show no dist program calls `PromoteMember`. Cheaper (3-5 days), but it changes what the
   dist protocols admit: a trust-level decision.
3. **Interim:** correct `PeerServe_dist`'s docstring now, and record the gap in `notes/audit.md`'s row.

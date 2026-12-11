---
upstream: known
checked: 2026-11-01
links:
  - etcd-io/etcd#21966 issue open: same root cause (IsLocalMemberLearner panics after a concurrent removal), different caller (Maintenance/Status)
  - etcd-io/etcd#22188 pr open: same bug; returns false instead of panicking in IsLocalMemberLearner, names the unary/stream interceptors' non-atomic check; awaiting ok-to-test, no review
  - etcd-io/etcd#22205 pr open: same root cause, fix in IsLocalMemberLearner for #21966; needs rebase, does not mention the interceptor
  - etcd-io/etcd#21967 pr closed: same root cause, earlier fix attempt, closed unmerged
  - etcd-io/etcd#18606 pr merged: related, not this bug (the same check-then-act fixed for another caller, 3374e27f1)
blocks-proof: yes
---

# server: a request arriving as the member's own removal is applied can crash the member

A unary gRPC request whose interceptor finds the local member in the cluster, just before the apply
loop applies that member's removal, then asks whether the member is a learner: the member is gone, and
`IsLocalMemberLearner` panics (zap `Panic`, not recovered), killing the member instead of answering the
request or stopping cleanly. A narrow race on a member being removed.

**Reproduction:** `TestUnaryInterceptorLearnerCheckRemovedMember` in
[`issues/etcd-unary-interceptor-learner-removed/learner_removed_test.go`](etcd-unary-interceptor-learner-removed/learner_removed_test.go),
copied into `server/etcdserver/api/membership` at
etcd-io/etcd@1573d59416efa220421c451f5266b24a5d8374ef (2026-10-28), go1.27.3 linux/amd64. It runs, in
order, the interceptor's two calls
([`IsMemberExist(MemberID()) && IsLearner()`](https://github.com/etcd-io/etcd/blob/1573d59416efa220421c451f5266b24a5d8374ef/server/etcdserver/api/v3rpc/interceptor.go#L53),
each under its own lock) with the apply loop's `RemoveMember` of the local member between them:

```
$ go test ./etcdserver/api/membership/ -run '^TestUnaryInterceptorLearnerCheckRemovedMember$' -count=1
    logger.go:146: ... PANIC	failed to find local ID in cluster members	{"cluster-id": "64", "local-member-id": "1"}
    learner_removed_test.go:37: the learner check of a request panicked: failed to find local ID in cluster members
FAIL
```

## Proof

yes: the verified fork carries #22188's fix (`c00a2dc06`, branch `goose-lean-learnerfix`: a removed
local member is no learner); before it, `EtcdServer.IsLearner`'s spec needed the premise
`membership.localKept` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__IsLocalMemberLearner.lean`).

## Notes

The test plays the interleaving sequentially on the cluster object rather than racing a request
against a removal on a running member; upstream's fix of the same pattern for another caller
(3374e27f1) used the gofail failpoint `afterIsMemberExist` for an integration test.

## Second trigger: `/readyz` while a restarted member replays its own bootstrap entry

(Added 2026-12-10, F12; coordinator-E #84 7585378113: the same root cause, so a section here rather than a
second file.) A member of a new cluster that crashed during its first start can restart with a backend
whose `members` bucket lacks the member itself: the backend's batch commit fell between two applies of
the first start's member entries, before the member's own. `RaftCluster.Recover` loads that prefix
([`cluster.go#L262-L266`](https://github.com/etcd-io/etcd/blob/f061acd09/server/etcdserver/api/membership/cluster.go#L262-L266)),
and the member's own entry is replayed from the WAL only after `Start`. `embed.StartEtcd` serves the
metrics mux, health endpoints included, right after `Start`
([`etcd.go#L281-L290`](https://github.com/etcd-io/etcd/blob/f061acd09/server/embed/etcd.go#L281-L290),
[`#L870-L890`](https://github.com/etcd-io/etcd/blob/f061acd09/server/embed/etcd.go#L870-L890)), so a
`/readyz` on `--listen-metrics-urls` in that window reaches `learnerCheck`
([`health.go#L440-L447`](https://github.com/etcd-io/etcd/blob/f061acd09/server/etcdserver/api/etcdhttp/health.go#L440-L447))
and `IsLocalMemberLearner`'s panic.

**What is observed:** a PANIC log with its stack; `net/http` recovers the panic and closes the
connection, so the probe gets EOF instead of a 503; the member survives and completes the replay. The
window lasts from `Start` to the apply of the member's own entry, usually milliseconds. A gRPC
`Maintenance.Status` in the same window would crash the process, but etcd's client listeners serve only
after `ReadyNotify`, which comes after the replay (`serve.go:133-137`), so etcd does not expose it.

**Reproduction:** `TestRestartLocalLastWindowHealth` in
[`bootstrap_boot_locallast_served_test.go`](etcd-unary-interceptor-learner-removed/bootstrap_boot_locallast_served_test.go),
with `bootstrap_boot_locallast_restart_test.go` and `bootstrap_locallast_helpers_test.go` beside it,
copied into `server/etcdserver` at etcd-io/etcd@f061acd09, go1.27.1 linux/amd64 (5 of 5 runs). It builds
the crash image from a real three-member first start whose local member is the last bootstrap entry,
restarts from it with `NewServer` and `Start`, holds the apply thread before the second entry, and serves
`etcdhttp.HandleHealth` as `embed.serveMetrics` does:

```
$ go test ./etcdserver -run '^TestRestartLocalLastWindowHealth$' -count=1 -v
    window: applied index 1, members [50c26bb873c44534], local present false
    logger.go:146: ... PANIC	failed to find local ID in cluster members	{"cluster-id": "28ce0cf2e0c30687", "local-member-id": "f833ca1c72a31f89"}
2026/12/10 06:47:47 http: panic serving 127.0.0.1:54088: failed to find local ID in cluster members
go.etcd.io/etcd/server/v3/etcdserver/api/membership.(*RaftCluster).IsLocalMemberLearner(...)
go.etcd.io/etcd/server/v3/etcdserver.(*EtcdServer).IsLearner(...)
go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp.learnerCheck.func1(...)
    bootstrap_boot_locallast_served_test.go:102: GET /readyz?verbose failed: Get "http://127.0.0.1:33301/readyz?verbose": EOF
    members after replay: [50c26bb873c44534 94d3dc45bd47415c f833ca1c72a31f89]
--- FAIL: TestRestartLocalLastWindowHealth (5.94s)
```

**Fixed by the same change:** `c00a2dc06` (the fork's, as #22188) applied to `f061acd09` makes the test pass
(`/readyz` answers 503: `[-]linearizable_read failed ... [+]non_learner ok`). At the verified fork the
whole window is benign (`nonissues/etcd-restart-from-interior-boot-data.md`). Not reported upstream;
whether it is worth a comment on #21966 is Upamanyu's call.

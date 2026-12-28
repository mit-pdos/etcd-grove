---
upstream: none
checked: 2026-12-28
links:
blocks-proof: no
---

# v3discovery: a member waiting for its peers never starts if the discovery etcd compacts its history

A new member that bootstraps through `--discovery-endpoints` and waits for the other members can wait
forever, even after all of them have registered. It happens when the discovery etcd compacts its history
while the member waits and the member then loses its connection (the discovery etcd restarts, say). The
member logs "waiting for peers from discovery service" about eight times a second and never starts.

**Expected:** the member should read the registered members again and start once they are all there, as
`JoinCluster` is meant to wait only "until all needed peers are returned".

**Impact:** clusters bootstrapped through a discovery etcd that compacts (`--auto-compaction-retention`, or
another user of the same etcd) and restarts or becomes unreachable while a member is waiting. Other keys must
have been written since the member began to wait. The members that registered later start, so the
cluster can come up short of a member. Restarting the stuck member fixes it: it is registered already, and reads
the full list.

**Reproduction:** `TestDiscoveryWaitAcrossCompaction` in
[`issues/etcd-discovery-wait-stuck-after-compaction/discovery_wait_compaction_test.go`](etcd-discovery-wait-stuck-after-compaction/discovery_wait_compaction_test.go),
copied into `server/embed` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22, `main`), go1.27.3:

```
$ (cd server && go test ./embed -run '^TestDiscoveryWaitAcrossCompaction$' -count=1 -v)
    discovery_wait_compaction_test.go:91: the first member still waits 10s after both registered; it started 81 new watches meanwhile
    --- PASS: TestDiscoveryWaitAcrossCompaction/restart (10.67s)
    --- FAIL: TestDiscoveryWaitAcrossCompaction/compact_and_restart (18.53s)
```

The same test without the compaction passes.

**Cause:** [`waitPeers`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/etcdserver/api/v3discovery/discovery.go#L367-L370) watches from the
revision of the member list read once, before the wait. After the compaction that revision is gone, so the watch ends with
`ErrCompacted`; `waitPeers` does not look at the response's error and returns, and
[`joinCluster`'s loop](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/etcdserver/api/v3discovery/discovery.go#L223-L225) calls it again with the same
revision, without a backoff. `getCluster` has the same loop.

## Proof

no: the member never starts, which is liveness; no theorem says that a member starts. The deployments of the top-level
theorems do not use discovery yet (#102 8158479007).

## Fix

No branch yet. When a watch ends before the members are all there, the loop could read the member list again
(`checkCluster`, which retries with a backoff) and watch from its new revision.

## Notes

The same mistake, a watch that ends on a compaction and is not restarted from a fresh read, is in the gRPC
resolver (`etcd-naming-resolver-stops-after-compaction.md`); the two have different causes in the code.

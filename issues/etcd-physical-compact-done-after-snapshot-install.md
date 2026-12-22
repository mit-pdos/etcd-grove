---
upstream: none
checked: 2026-12-22
links:
  - etcd-io/etcd#11817 pr merged: related, where an interrupted compaction releases its waiter (to fix a deadlock between Restore and a compaction)
blocks-proof: no
---

# etcdserver: a physical compaction succeeds although a snapshot install interrupted it

A `Compact` request with `Physical` set (`etcdctl compaction --physical`,
`clientv3.WithCompactPhysical()`) returns success on a member that installs a snapshot from the leader
while its compaction runs, although the compacted revisions are still in the member's database.

**Expected:** the request should succeed only once the compacted entries "are totally removed from the
backend database", as [the API](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/api/etcdserverpb/rpc.proto#L700-L703) says, and otherwise wait or fail.

**Impact:** low. It needs a physical compaction sent to a follower that then falls behind far enough to be
sent a snapshot, before its compaction is done (a large store, whose compaction runs in batches with
pauses). A caller that defragments after the request, the usual reason for `--physical`, frees less space
than expected. No data is wrong: the member runs the compaction again from the installed snapshot.

**Reproduction:** `TestV3PhysicalCompactDuringSnapshotInstall` in
[`issues/etcd-physical-compact-done-after-snapshot-install/physical_compact_snapshot_test.go`](etcd-physical-compact-done-after-snapshot-install/physical_compact_snapshot_test.go),
copied into `tests/integration` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22, `main`), go1.27.3 linux/amd64 (three
members; `--compaction-batch-limit` and `--compaction-sleep-interval` set so that compacting 400
revisions takes minutes; the target is partitioned and catches up from a snapshot); 3 of 3 runs fail:

```
$ (cd tests && go test ./integration -run '^TestV3PhysicalCompactDuringSnapshotInstall$' -count=1)
--- FAIL: TestV3PhysicalCompactDuringSnapshotInstall (6.66s)
        	Error:      	"455" is not less than "150"
        	Messages:   	the physical compaction at 390 succeeded, but 455 revisions are in the member's backend
FAIL
```

**Cause:** installing the snapshot [closes the store's `stopc`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/storage/mvcc/kvstore.go#L306),
which interrupts the running compaction; the failed job then
[closes the request's channel](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/storage/mvcc/kvstore.go#L254) as a finished one does.
[`EtcdServer.Compact`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/etcdserver/v3_server.go#L403-L416) cannot tell the two apart and reports
success.

## Proof

no: `EtcdServer.Compact.spec` covers only requests without `Physical`.

## Fix

Not written. The channel could carry the compaction's error, which `EtcdServer.Compact` would return.

## Notes

- Fails in the same way at the goosed fork's `7231ab3594c` (3 of 3).
- A stop interrupts the compaction too. There the unfixed server crashes instead (3 of 3 runs, a member
  removed while it compacts): the woken handler commits on the closed backend
  (`etcd-read-after-backend-close-panic`).
- A compaction still queued when the snapshot is installed hangs instead
  (`etcd-restore-pending-compaction-unclosed`).

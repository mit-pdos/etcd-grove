---
upstream: none
checked: 2026-12-22
links:
  - etcd-io/etcd#14338 issue closed: a removed member that does not stop, for another cause (a stuck disk)
  - etcd-io/etcd#22189 issue open: related, the same shutdown order (the backend closed while requests use it), a crash rather than a hang
blocks-proof: no
---

# etcdserver: a member removed from the cluster never stops while a client has stalled reading a snapshot from it

When a member is removed from the cluster while a client is downloading a snapshot from it
(`etcdctl snapshot save`) and the client stops reading, the member never finishes stopping: the etcd
process stays up until the client goes away. A client that is only slow delays the stop until its
download ends.

**Expected:** a removed member should stop within a bounded time, whatever its clients do, as it does
when no snapshot is being read.

**Impact:** low. It needs a member removed while a snapshot is being read from it by a client whose
connection stays up but which does not read (its disk is full or stuck, or it is paused), and a database
larger than the connection's buffers. Default configuration, any cluster of two or more members.
Meanwhile the member holds its data directory and ports, and requests that need the backend, such as
`Status`, hang. A stop by signal is not affected: it closes the client connections first.

**Reproduction:** `TestV3RemovedMemberStopsDuringSnapshot` in
[`issues/etcd-removed-member-stalled-snapshot-no-stop/removed_member_snapshot_test.go`](etcd-removed-member-stalled-snapshot-no-stop/removed_member_snapshot_test.go),
copied into `tests/integration` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1 (2026-12-22, `main`), go1.27.3 linux/amd64 (three
members, 60 MB of data; the client reads 1 KB of the snapshot, then nothing); 3 of 3 runs fail:

```
$ (cd tests && go test ./integration -run '^TestV3RemovedMemberStopsDuringSnapshot$' -count=1)
--- FAIL: TestV3RemovedMemberStopsDuringSnapshot (26.36s)
    removed_member_snapshot_test.go:74: the removed member has not stopped 20s after its removal
FAIL
```

**Cause:** the [snapshot handler](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/etcdserver/api/v3rpc/maintenance.go#L146-L158) keeps a bbolt
read transaction open until the client has taken the whole snapshot. A removed member stops itself with
its gRPC server still up, and [`Cleanup`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/etcdserver/server.go#L961-L965) closes the backend:
bbolt's `DB.Close` waits for the open read transactions, with `bemu` held for writing. Nothing tells the
handler to give up, and [`etcdmain`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/etcdmain/etcd.go#L190) exits only when the server has stopped.

## Proof

no: liveness; the stop's specs are partial correctness.

## Fix

Not written. The snapshot handler could end its stream when the server is stopping (close the pipe's
reader, so that `WriteTo` returns and the transaction is rolled back).

## Notes

Fails in the same way at the goosed fork's `7231ab3594c` (3 of 3). The read gate proposed for
`etcd-read-after-backend-close-panic` does not change it: opening the snapshot is behind the gate, sending
it is not.

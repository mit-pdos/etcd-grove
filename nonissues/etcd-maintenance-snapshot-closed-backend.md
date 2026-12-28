---
upstream: none
checked: 2026-12-09
links:
  - etcd-io/etcd#22189 issue open: related, not this path (the same closed-backend read, from `Maintenance/Status` during shutdown)
  - etcd-io/etcd#21873 pr closed: the same class (a holder of `s.be` using it across `applySnapshot`'s swap and close), for `monitorKVHash`
  - etcd-io/etcd#20553 pr merged: the same class for `Defragment` (it now holds `bemu`); does not touch `Snapshot`
blocks-proof: no
---

# etcdserver: a Maintenance `Snapshot` request racing a snapshot install can stop the member

In a cluster of two or more members, a client's `Maintenance/Snapshot` stream can reach the backend that a
concurrent install of a leader's snapshot is replacing. If the install swaps the backend and closes the old one
before the handler uses it, the handler panics on a nil transaction and the member exits.

**Why not an issue:** reproduced only with an added sleep in the handler. No failpoint etcd has stands in for it.

**How** (etcd-io/etcd `4fdcfabf5d6`):
- The handler fetches the backend twice and uses it without holding `bemu`
  (`server/etcdserver/api/v3rpc/maintenance.go:141`: `ReadStorageVersion(ms.bg.Backend().ReadTx())`;
  `:146`: `ms.bg.Backend().Snapshot()`). `EtcdServer.Backend` takes `bemu.RLock` only to read the pointer
  (`server/etcdserver/server.go:2455`).
- `applySnapshot` swaps `s.be` under `bemu` (`server.go:1141-1142`) and then closes the old backend in a
  goroutine that waits for no user of it (`server.go:1183`). `backend.Close` stops the batch loop, which leaves the
  transactions nil, and closes the bbolt database (`server/storage/backend/backend.go:484`).
- On the closed backend both uses dereference a nil transaction: the version read at
  `server/storage/backend/read_tx.go:103`, and `Snapshot`'s commit (`backend.go:385`), through the pre-commit hook, at
  `server/storage/backend/batch_tx.go:195`.
- `Defragment`, `StorageVersion` and `Compact` hold `bemu` while they use the backend; a snapshot sent to a peer is
  made by the apply loop, which also runs the install. `Status` reads only counters. A snapshot that is already open
  is safe: bbolt's `Close` waits for its read transaction.

**Reproduction:** `TestV3MaintenanceSnapshotDuringInstall` in
[`v3_snapshot_install_test.go`](etcd-maintenance-snapshot-closed-backend/v3_snapshot_install_test.go), copied into
`tests/integration` at etcd-io/etcd@4fdcfabf5d6, go1.27.3, with
[`sleep-version.patch`](etcd-maintenance-snapshot-closed-backend/sleep-version.patch) or
[`sleep-snapshot.patch`](etcd-maintenance-snapshot-closed-backend/sleep-snapshot.patch), which sleep 200 ms between
`Backend()` and its first or second use. A follower installs the leader's snapshot while eight clients stream
`Snapshot` from it:

```
$ go test ./integration -run TestV3MaintenanceSnapshotDuringInstall -count=5
panic: runtime error: invalid memory address or nil pointer dereference
[signal SIGSEGV: segmentation violation ...]
```

Without the sleep, 60 runs passed (on an earlier version of the fork, with the same path). The closest failpoint,
`beforeCommit`, sleeps while it holds the batch lock, which `Close` waits for: 8 runs at 20 ms passed, and at 100 ms
the runs timed out before the race.

## Proof

no: the online Snapshot is proved (`maintenanceServer.Snapshot`,
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/SnapshotServiceLinked.lean`) for a cluster of one voter, where no
snapshot is installed (`eligible`, `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/SnapshotPoolLinked.lean`).
For more voters no result covers it, and the dist example's other clients send no `Snapshot` request. Removing the
one-voter limit needs the fix.

## Fix

No branch. The handler should hold `bemu` as a reader from choosing the backend until the snapshot is open, as
`StorageVersion` and `Compact` do. Tried on 2026-12-24 on top of an earlier version of the fork: 5 runs pass with 200 ms
sleeps at both uses under the lock, and 5 without, with `-race`. An install then waits at most for one version read, one
commit and the start of a read transaction.

## Notes

Found while sketching the data component's live-install phase (#92, H7). The fix for
`etcd-read-after-backend-close-panic` does not close this window: it makes a stop wait for the requests, not an install. The `Hash` RPC
has the same fault at this commit (`store.hash` reads `s.b` with no lock, `server/storage/mvcc/kvstore.go:156`);
upstream fixed it in #22609, and the fix above does not cover it.

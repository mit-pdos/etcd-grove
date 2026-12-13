---
upstream: none
checked: 2026-12-12
links:
  - etcd-io/etcd#13766 pr merged: related (the post-lock hook that moves the consistent index inside the apply)
blocks-proof: no
---

# etcdserver: after installing a snapshot, the recovered stores write the new backend before its post-lock hook is set

`applySnapshot` opens the snapshot's backend and recovers the lessor (`lessor.Recover`: `initAndRecover` creates the
`lease` bucket and force-commits) and the KV store (`kv.Restore`, which may resume a scheduled compaction) before
`newbe.SetTxPostLockInsideApplyHook` (`server.go:1113-1137` at etcd-io/etcd@8b012706e4ed, the fork pin); the alarm and
auth stores and the cluster (`MustCreateBackendBuckets`) follow (`:1157-1171`). Their sessions do not move the
consistent index, and their commits store the one `SetBackend` loaded from the snapshot (`:1110`).

**Why not an issue:** these writes are bucket creations on a database that already has every bucket (a snapshot
database is a member's backend, whose buckets were created at its first start), so they change nothing; `Recover`s
read; the resumed compaction is the one the snapshot's own state schedules (`etcd-compaction-writes-outside-entry`).
The commits store the snapshot's index with the snapshot's contents. At a first start the same constructors run before
the hook too (`server.go:358-424`): that is the boot window at stored index 0, covered by
`etcd-first-start-auth-buckets-absent`. By code reading.

## Proof

no: a write that leaves the rest buckets as they are keeps the batch lock's invariant (`restImg_congr`); at a first
start the boot window's arm of `restImg` (stored index 0, `bootWinOk`) covers the creations (`bootWinOk_insert`).

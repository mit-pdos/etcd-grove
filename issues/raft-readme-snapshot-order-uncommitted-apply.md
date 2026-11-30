---
upstream: none
checked: 2026-11-29
links:
  - etcd-io/raft#558 issue open: related, not this bug: a crash between a Ready's entries and its HardState (the README's order) during a joint conf change elects a leader missing committed entries
blocks-proof: no
---
# raft: writing a snapshot `Ready` in the README's order (entries, then `HardState`, then snapshot) lets a crash apply entries that were never committed, or panic at restart

A follower that receives a snapshot and writes the `Ready` as the README's step 1 says ("Entries
first, then HardState and Snapshot") and crashes after the `HardState` and before the snapshot
restarts with the snapshot's index as its commit index on its old log. If its log reaches that index,
raft hands the entries there back as committed, although the cluster never committed them: with
voters 1, 2, 3, node 3 leads term 1, is cut off and appends entries at indexes 2 to 9; node 1 leads
term 2, commits other entries at 2 to 6, snapshots at 6 and sends node 3 the snapshot; node 3 writes
`HardState{Term: 2, Commit: 6}`, crashes, restarts, and applies its own term-1 entries 2 to 6, so its
state machine diverges from the others'. If its log is shorter (a follower that was merely behind),
the restart panics instead: "state.commit 6 is out of range [0, 1]".

**Expected:** a node that persisted a `Ready` in the order
[the README's step 1](https://github.com/etcd-io/raft/blob/b867cf13f6bc0dae21204302df97bc2355c3af55/README.md?plain=1#L116)
prescribes should restart and apply only committed entries, whatever point a crash interrupts the
writes at; if the order is not crash-safe, the README should say that the snapshot must be written
first (as etcd does) or atomically with the rest.

**Impact:** an application that follows the README's order with separate durable writes, on a
follower that receives a snapshot (it fell behind the leader's compaction) and crashes between the
`HardState` write and the snapshot write. The divergence needs the follower's log to reach the
snapshot's index with entries the cluster did not commit, which a deposed leader's uncommitted tail
provides; otherwise the node panics at every restart until its storage is repaired. etcd is not
affected: it writes the snapshot before the `HardState` and entries
([`server/etcdserver/raft.go`](https://github.com/etcd-io/etcd/blob/main/server/etcdserver/raft.go),
`SaveSnap` before `Save`), and its recovery ignores snapshots above the WAL's last `HardState`
commit (`wal.ValidSnapshotEntries`). Present in v3.7.0 and `main` (ae830f4a15a0).

**Reproduction:** `TestReadmeOrderSnapshotCrashAppliesUncommittedEntries` and
`TestReadmeOrderSnapshotCrashRestartPanics` in
[`issues/raft-readme-snapshot-order-uncommitted-apply/readme_snapshot_order_test.go`](raft-readme-snapshot-order-uncommitted-apply/readme_snapshot_order_test.go)
(three `RawNode`s on `MemoryStorage`s, each `Ready` handled as the README describes: entries, then
`HardState`, then snapshot, messages sent after, committed entries applied; node 3 crashes on the
snapshot `Ready` after writing its `HardState` and restarts with `NewRawNode` from its storage),
copied into the module root at etcd-io/raft@b867cf13f6bc (v3.7.0, 2026-06-03), go1.26.4 linux/amd64
(also fails at `main`, ae830f4a15a0):

```
$ CGO_ENABLED=0 go test -vet=off . -run '^TestReadmeOrderSnapshotCrash' -count=1
--- FAIL: TestReadmeOrderSnapshotCrashAppliesUncommittedEntries (0.00s)
    readme_snapshot_order_test.go:182: index 2: node 1 applied 2/"", node 3 applied 1/"uncommitted0"
    readme_snapshot_order_test.go:182: index 3: node 1 applied 2/"committed0", node 3 applied 1/"uncommitted1"
    readme_snapshot_order_test.go:182: index 4: node 1 applied 2/"committed1", node 3 applied 1/"uncommitted2"
    readme_snapshot_order_test.go:182: index 5: node 1 applied 2/"committed2", node 3 applied 1/"uncommitted3"
    readme_snapshot_order_test.go:182: index 6: node 1 applied 2/"committed3", node 3 applied 1/"uncommitted4"
--- FAIL: TestReadmeOrderSnapshotCrashRestartPanics (0.00s)
    readme_snapshot_order_test.go:204: node 3's restart panicked: 3 state.commit 6 is out of range [0, 1]
FAIL
```

With the crash moved after the snapshot write (the whole of step 1 durable), both tests pass.

**Cause:** restoring a snapshot sets the commit index to the snapshot's index
([`raftLog.restore`](https://github.com/etcd-io/raft/blob/b867cf13f6bc0dae21204302df97bc2355c3af55/log.go#L466-L470)),
so the snapshot `Ready`'s `HardState` carries that commit, which is sound only together with the
snapshot: writing the snapshot (`MemoryStorage.ApplySnapshot`) is what discards the old log. With the
`HardState` durable and the snapshot not, a restart
([`newRaft`](https://github.com/etcd-io/raft/blob/b867cf13f6bc0dae21204302df97bc2355c3af55/raft.go#L481-L483),
[`loadState`](https://github.com/etcd-io/raft/blob/b867cf13f6bc0dae21204302df97bc2355c3af55/raft.go#L2037-L2044))
takes the commit index over the old log: it panics when the log ends below it, and otherwise accepts
it, treating every entry of the old log up to it as committed, whether or not it matches the leader's.

## Proof

no: the verified drivers use etcd's order (the snapshot first), never the README's; #66's split of a
snapshot `Ready` into separate writes (landing point A: kvraft writes the snapshot alone first) would
be blocked only if it used the README's order. Raft's fork (branches
`raft37-goose-lean-a2-commitraise`, `f3888e784`, and `raft37-goose-lean-noax-wire-core-commitraise`,
`099a772b7`, pinned as `RAFT_REV`/`RAFT_NOAX_REV` since #66 landing point A) documents the
snapshot-first order in its README and makes that order restartable by raising the commit index at
restart to the storage's first index − 1 (a snapshot durable without its `HardState` panicked in
`loadState` before: "state.commit 1 is out of range [6, 6]").

## Fix

Not written. Change README step 1 to the order etcd uses: the snapshot first (its write discarding
the log before it), then the entries, then the `HardState`, or all atomically; say that writing the
`HardState` before the snapshot is unsafe under crashes. For that order to restart without a panic
when the crash falls between the snapshot and the `HardState` (a storage with no older snapshot to
fall back on, unlike etcd's WAL), raise the commit index at restart to the storage's first index − 1
when the stored commit is below it (every entry up to a snapshot is committed). Making raft tolerate
the README's order instead would need it to lower the commit index to the last index and drop a
conflicting tail it cannot identify, which defeats raft's check for a lost or truncated log.

## Notes

Found 2026-11-29 while designing #66's split of snapshot `Ready`s (the panic case), and by an
independent review of the fix (the divergence). doc.go's step 1 lists the three in another
order, `HardState` first ([`nonissues/raft-docgo-readme-write-order.md`](../nonissues/raft-docgo-readme-write-order.md)).

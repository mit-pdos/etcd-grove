---
upstream: none
checked: 2026-11-29
links:
blocks-proof: no
---

# raft: persisting a Ready in the README's order, a crash before the snapshot write makes the restart panic

A follower that receives a snapshot (`MsgSnap`) gets a Ready carrying the snapshot and a HardState
whose commit is the snapshot's index. An application that persists the Ready in the order raft's
README gives, entries first, then HardState and Snapshot, and crashes between the HardState write
and the snapshot write, leaves a stored log that ends below the stored commit: the restart panics
in `NewRawNode` with "state.commit 6 is out of range [0, 1]".

**Expected:** the order the README documents for writing a Ready should leave a state a restart
can load: [README "Usage", step 1](https://github.com/etcd-io/raft/blob/ae830f4a15a0bdb5f59bb7988e50663e92cc028f/README.md#L117) ("Entries first, then HardState and
Snapshot").

**Impact:** an application whose storage applies a snapshot in place (as `MemoryStorage.ApplySnapshot`
does: it drops the whole log) and that follows the README order, on a follower that was behind and
is sent a snapshot, when the machine crashes between the two writes (the window is one write).
etcd is not affected: its `raftNode` writes the snapshot before the HardState and entries, and
at recovery `wal.ValidSnapshotEntries` ignores a snapshot above the WAL's last HardState commit
and starts from an older one. Not a wrong result: the node refuses to start.

**Reproduction:** `TestReadmeOrderSnapshotRestart` in
[`issues/raft-readme-snapshot-write-order/readme_snapshot_order_test.go`](raft-readme-snapshot-write-order/readme_snapshot_order_test.go)
(a three-node cluster, node 1 leader, node 3 cut off while the leader commits and compacts, then
reconnected; node 3's driver persists its snapshot Ready as the README says and crashes before the
snapshot; the restart rebuilds a `MemoryStorage` from what is durable), copied into the module root
at etcd-io/raft@ae830f4a15a0 (2026-11-19), go1.26.11 linux/amd64:

```
$ CGO_ENABLED=0 go test -vet=off -run TestReadmeOrderSnapshotRestart -count=1 -v .
3 state.commit 6 is out of range [0, 1]
    readme_snapshot_order_test.go:206: crash: durable snap 0, hs commit 6, log last 1; restart PANICS: 3 state.commit 6 is out of range [0, 1]
--- FAIL: TestReadmeOrderSnapshotRestart (0.00s)
FAIL
```

**Cause:** the Ready's HardState has `Commit` = the snapshot's index, because
[`raftLog.restore`](https://github.com/etcd-io/raft/blob/ae830f4a15a0bdb5f59bb7988e50663e92cc028f/log.go) sets `committed` to it. The log the storage still holds ends below
that. At restart [`loadState`](https://github.com/etcd-io/raft/blob/ae830f4a15a0bdb5f59bb7988e50663e92cc028f/raft.go#L2029-L2032) panics unless
`committed <= hs.Commit <= lastIndex`, and the README order makes the HardState durable first. A
Ready that also carries entries (above the snapshot's index) makes the order worse: written first,
they leave a gap in a log that has to be contiguous (`MemoryStorage.Append` refuses it). Writing
the snapshot first has the opposite problem, the stored HardState's commit is below the snapshot,
which a restart cannot load either, but the application does not hit it in etcd's recovery.

## Proof

no: the verified kvraft driver writes etcd's order (snapshot, entries, HardState), and the fork's
fix 2 (the commit read from the HardState is raised to the storage's first index - 1 at restart,
branch `raft37-goose-lean-a2-commitraise`) makes a restart load a snapshot that is durable without
its HardState. The fork's README prescribes snapshot, entries, HardState
(`/shared/tmp/i66/lead/raft-a2/README.md`, step 1).

## Fix

A documentation fix: step 1 should prescribe the snapshot first (the log before it discarded), then
entries, then HardState, as the fork's README does; `doc.go` says the same thing differently
([nonissue](../nonissues/raft-doc-readme-write-order-inconsistent.md)). Making the restart accept
the README order would need raft to lower the commit to the last index, which defeats the check
that detects a lost or truncated log.

## Notes

Found 2026-11-29 while designing the restart of the verified kvraft driver (#66). The test's driver
is the whole simulation in the file (`sdisk`, `runSnapOrder`); in this run the Ready carried no
entries, so the panic is the HardState-before-snapshot window alone.

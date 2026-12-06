---
upstream: known
checked: 2026-12-06
links:
  - etcd-io/etcd#22442 issue open: describes this trigger as a "related gap" of the own-snapshot bug; the PR fixes both
  - etcd-io/etcd#22443 pr open: the fix (a received snapshot's record truncates the entries above it)
blocks-proof: yes
---
# etcd: a member restarted after installing a received snapshot gets back the log entries the snapshot discarded

Take a follower whose log holds uncommitted entries of an old term above index `k`. When it
installs a leader's snapshot at `k` with a different term, it discards those entries in
memory (raft's `raftLog.restore`, `MemoryStorage.ApplySnapshot`). Its WAL keeps them:
`wal.ReadAll` returns every entry record whose index is above the start snapshot's, wherever
the record sits relative to the snapshot record (`server/storage/wal/wal.go`, `ReadAll`:
`if e.GetIndex() > w.start.GetIndex()`). If the member restarts before any entry above `k`
reaches it (an appended entry above `k` truncates the stale ones in `ReadAll`), `bootstrap`
rebuilds its `MemoryStorage` as the snapshot at `k` (term `t`) followed by the old entries.
Their terms are usually below `t`, so the log's terms go down. They can also be above `t`.
Either way, raft never builds such a log.

**Why not an issue:** this trigger does no harm. The member never acknowledged an entry above
`k` that a commit counted. The evidence is below. The same `ReadAll` check has a second
trigger, a member's own snapshot covering entries that overwrote a stale tail, and that one
does lose committed writes:
[`issues/etcd-wal-own-snapshot-resurrects-truncated-tail.md`](../issues/etcd-wal-own-snapshot-resurrects-truncated-tail.md).

`TestReadAllKeepsEntriesAboveLaterSnapshot` in
[`nonissues/etcd-wal-stale-entries-above-snapshot/wal_stale_test.go`](etcd-wal-stale-entries-above-snapshot/wal_stale_test.go)
shows the WAL's behavior with etcd's own sequence of calls: the raft loop's `SaveSnap` of a
received snapshot, then `Save` of its hard state with no entries. It was run in `examples/`
when that module's etcd was the fork before its fix (`ab3c28d9a`, the WAL code upstream's),
with go1.27.1, and failed:

```
wal_stale_test.go:50: entry index 4 term 1
wal_stale_test.go:50: entry index 5 term 1
wal_stale_test.go:52: hard state term 2 commit 3
wal_stale_test.go:54: ReadAll after a snapshot at 3 (term 2) returned 2 entries of the old log above it
```

**Why the restarted follower F does no harm.** Compare F with its *virtual log*: the log it
had before the snapshot.
- raft restores a snapshot only when F's entry at `k` has a different term (otherwise it
  fast-forwards: raft v3.7.0 `raft.go:1912`). The snapshot's entry at `k` is committed, in a
  term at most F's current term, which F saved with the snapshot. So F's virtual log lacks a
  committed entry.
- Votes compare only the last index and term (`isUpToDate`, `log.go:442`). The restarted log's
  last index and term are the virtual log's. By leader completeness, a candidate whose virtual
  log lacks a committed entry wins no election. So F wins none while the stale entries are
  there, whatever their terms.
- F's votes for others are exactly the votes its virtual log would give. That log is a
  genuine raft log of the same history.
- F's acknowledgements cover only indices up to `k`, which were committed without it:
  - a `MsgApp` at `k` with no entries;
  - the reply to a `MsgApp` below its commit index (`raft.go:1795`);
  - heartbeats commit at most `min(match, commit)`, which is at most `k`.
- A leader's `MsgApp` at `k` with entries always conflicts at `k+1`, which truncates the stale
  tail in memory and, through the new entry record, in `ReadAll`. No leader of F's term or
  later holds a stale `(index, term)` pair, because that would put F's old entry at `k` into
  its log.
- So no commit ever depends on the stale entries. They are never committed or applied, and
  they are gone at the next append.

Nothing on the restart and apply path checks terms either: `MemoryStorage.Append`,
`newRaft`/`loadState` (`raft.go:2037`, the commit index only), `becomeLeader`
(`pendingConfIndex = lastIndex`, no scan), etcd's `verify.validateConsistentIndex`,
`wal.Verify` and `schema.UnsafeUpdateConsistentIndex` (the index only). A stale conf change
stays inert because it is never committed.

**Simulation.** `TestRaftWALSimulation` in
[`issues/etcd-wal-own-snapshot-resurrects-truncated-tail/`](../issues/etcd-wal-own-snapshot-resurrects-truncated-tail/own_snapshot_sim_test.go)
drives raft v3.7.0 `RawNode`s over the real WAL with etcd's calls. It runs 3 and 5 nodes, with
and without PreVote+CheckQuorum, and injects drops, partitions, crashes (each snapshot install
is followed by a crash with probability 1/2) and compaction to the applied index. For this trigger it ran over a
WAL with only the own-snapshot half of the fix: an entry at or below the start truncates, so
only received-snapshot stale tails survive. Over 9,000 runs:
- 640 restarts brought back a stale tail;
- 0 leaders were elected while holding one;
- 0 safety violations (applied entries agree; every new leader holds every committed entry);
- 0 panics.

On upstream's WAL, by contrast, 45 runs lost a committed entry, all after an own-snapshot
resurrection.

## Proof

yes: the restart plan's image of a stopped member (`srvDiskImage`, `InvRestart.lean`) says the
WAL's records hold the node's durable state (`StorageHolds S σ`, what raft's `RestartNode`
checks). Raft's durable state after a snapshot has no entries above it (`RaftState.next`). A
member stopped in the window above has WAL records with the stale tail, so the image is false
of it, and the durability of a restart (R2b-1, `notes/restart-plan.md`) cannot be proved as
stated, harmless or not. The proof uses the fork's `ReadAll` fix (branch `goose-lean-walsnap`
of `upamanyus/etcd`, `6293455e0` revised by `ce3dbc097`). At the start snapshot's record, the
entries above it go when the snapshot is above the commit index saved before it: exactly a
received snapshot. The fork's change has its own defect after a dangling received-snapshot
record: `nonissues/etcd-fork-wal-readall-gap-after-received-snapshot.md`.

## Notes

Found while drafting R2b-1 (2026-11-02). The harm question, which was open then, was settled
on 2026-12-06 by the argument and simulation above. The same investigation found the
own-snapshot issue.

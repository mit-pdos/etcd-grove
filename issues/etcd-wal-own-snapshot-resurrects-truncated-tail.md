---
upstream: known
checked: 2026-12-06
links:
  - etcd-io/etcd#22442 issue open: this bug (both triggers described; reopened by a maintainer 2026-11-04 after a real-server reproduction that shows a timeout)
  - etcd-io/etcd#22443 pr open: the fix (an entry at or below the start snapshot truncates; a received snapshot truncates)
blocks-proof: yes
---
# wal: a member restarted after its own snapshot can vote out a committed write

A member can hold an uncommitted tail of an old leader in its WAL. If a new leader overwrote
part of that tail, the member gets the overwritten entries back on restart when its last disk
snapshot covers every overwriting entry. Its log's last term drops to the old leader's term,
so it grants votes that its real log would refuse. In a 3-member cluster its vote can then
elect a leader that lacks a write acknowledged to a client and committed with this member.
That leader commits and applies a different entry at the write's index, and the members'
state machines diverge.

**Expected:** a restarted member's raft log should be the log raft had when it stopped:
`bootstrap` rebuilds `MemoryStorage` from `ReadAll` on that assumption. An acknowledged write
is never lost.

**Impact:** default configuration, any cluster size of three or more. It takes these steps:
1. A leader is cut off and keeps accepting proposals until it steps down.
2. A new leader overwrites only part of that tail, and its entries commit with the old
   leader's vote.
3. The old leader applies them and takes its disk snapshot (`--snapshot-count`) at an applied
   index that covers every entry it wrote after the overwrite.
4. It restarts before writing another entry.
5. An election follows in which its vote decides, and the candidate lacks the committed
   entries.

Rare, but more likely with a small `--snapshot-count` or a lull in traffic. Users of the `wal`
package that snapshot more often hit it more easily. The check is from 2015
([84f62f21e](https://github.com/etcd-io/etcd/commit/84f62f21e)) and is on every release
branch.

**Reproduction:** `TestOwnSnapshotResurrectsTruncatedTail` in
[`issues/etcd-wal-own-snapshot-resurrects-truncated-tail/own_snapshot_resurrect_test.go`](etcd-wal-own-snapshot-resurrects-truncated-tail/own_snapshot_resurrect_test.go),
with its harness in
[`own_snapshot_sim_test.go`](etcd-wal-own-snapshot-resurrects-truncated-tail/own_snapshot_sim_test.go).
Both files are copied into `server/storage/wal` (package `wal_test`) at
etcd-io/etcd@ba12fade988899cbf8e708feb38d23b0954f4587 (2026-12-04), with go.etcd.io/raft/v3
v3.7.0 and go1.27.3.

The test drives three raft `RawNode`s that persist through the real WAL. It follows etcd's
call sequence in three places:
- the raft loop
  ([raft.go](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/raft.go#L245-L291)):
  `SaveSnap` of a received snapshot, then `Save`, `ApplySnapshot` and `Append`;
- `EtcdServer.snapshot`
  ([server.go](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/server.go#L2109-L2128)):
  `CreateSnapshot` at the applied index, then `SaveSnap` (the WAL record), then compact;
- `bootstrap`
  ([bootstrap.go](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/bootstrap.go#L667-L750)):
  `wal.Open` at the newest WAL snapshot, then `ReadAll`, `ApplySnapshot`, `SetHardState` and
  `Append`.

The run, plain and with PreVote+CheckQuorum:

1. In term 2, n1 leads, then is cut off with five uncommitted entries (indices 4..8).
2. n2 wins term 3 with n3's vote. Its no-op entry 4/3 reaches n3, and then the n2-n3 link
   fails.
3. n2's write `a` (5/3) commits with n1, which truncates its tail and applies it.
4. n1 takes its disk snapshot at 5 and restarts.
5. n3, whose log ends at 4/3, wins with n1's vote. It commits its own entry 5/4 and applies it.

```
$ cp issues/etcd-wal-own-snapshot-resurrects-truncated-tail/*_test.go <etcd>/server/storage/wal/
$ cd <etcd>/server && go test ./storage/wal -run TestOwnSnapshotResurrectsTruncatedTail -v
    own_snapshot_resurrect_test.go:126: after n1 rejoins n2: n1 [1 2 2 3 3] (applied 5) n2 [1 2 2 3 3] (applied 5) n3 [1 2 2 3]
    own_snapshot_resurrect_test.go:133: n1 snapshot at 5, memory log [3]
    own_snapshot_resurrect_test.go:135: n1 after restart: first 5 log [3 2 2 2]
    own_snapshot_resurrect_test.go:141: n3 state StateLeader term 4 log [1 2 2 3 4]
    own_snapshot_resurrect_test.go:169: violation: SAFETY: leader 3 (term 4) has term 4 at committed index 5 (term 3)
    own_snapshot_resurrect_test.go:169: violation: SAFETY: node 3 applies 5 = {4 }, committed {3 a}
--- FAIL: TestOwnSnapshotResurrectsTruncatedTail
```

(The logs list the terms from the snapshot's index on.) With
[`fork-fix.patch`](etcd-wal-own-snapshot-resurrects-truncated-tail/fork-fix.patch) applied
(`patch -p1` in the etcd checkout), the test passes, and so do the package's own tests. The
patch carries the two lines of our fork's fix; PR #22443 makes the same change. With the
patch, n1 restarts with the snapshot alone and n3 cannot win.

`TestRaftWALSimulation` in the same file is a randomized version of the test. It runs 3 and 5
nodes, with and without PreVote+CheckQuorum, and injects message loss, partitions, crashes
(some right after a snapshot install) and aggressive compaction. It is skipped unless
`WALSIM_SEEDS` is set (`WALSIM_SEEDS=3000 TMPDIR=/dev/shm`, about 7 minutes). Over 9,000 runs
it found 45 with a lost committed entry on the WAL at that commit, each after an own-snapshot
resurrection. With the fix, about 45,000 runs restored no stale entry. One of those runs
reported a violation anyway, with no restored entries: it did not recur in about 40,000 reruns
of the same seeds and settings, its trace was not kept, and it is unexplained (see Notes).

**Cause:** `ReadAll` replays an entry record's truncation only when the entry's index is
above the start snapshot's
([wal.go#L495](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/storage/wal/wal.go#L495)).
The overwriting entries are at or below the snapshot, and the stale entries above it were
written before them, so `ReadAll` returns the stale entries. Nothing on the restart path
checks terms. raft compares votes by the last entry (`isUpToDate`, raft `log.go:442`). A
follower whose commit index is past a `MsgApp`'s index acknowledges its commit index (raft
`raft.go:1795`). As a result, the restarted member's vote and its acknowledgement count for a
leader whose log differs from the member's committed log at that index.

## Proof

yes: our fork's `ReadAll` fix ([`fork-fix.patch`](etcd-wal-own-snapshot-resurrects-truncated-tail/fork-fix.patch),
branch `goose-lean-walsnap` of upamanyus/etcd, `6293455e0` revised by `ce3dbc097`, in every
etcd pin since) is what the restart image `srvDiskImage`/`StorageHolds` (`InvRestart.lean`)
needs: an entry written at or below the start snapshot truncates.

## Notes

This is the own-snapshot trigger of `ReadAll`'s defect. The received-snapshot trigger, the
other half of #22442, is
[`nonissues/etcd-wal-stale-entries-above-snapshot.md`](../nonissues/etcd-wal-stale-entries-above-snapshot.md),
and no harm comes from it. #22442's real-server reproduction shows only a client timeout. This
test shows an acknowledged write lost. If anything goes upstream, it is this test, as a
comment on #22442.

The simulation's one unexplained violation on the fixed WAL (2026-12-06, seeds 0..299,
`WALSIM_SEEDS=300`) came from a run whose output kept only the totals line. raft's election
timeouts are randomized outside the seed, so a rerun cannot replay it. Until a trace is
caught (`TRACE=1` prints the first failing run), it may be a harness artifact or an unrelated
bug. It does not involve restored entries.

---
upstream: known
checked: 2026-12-08
links:
  - hashicorp/raft#767 issue open: this bug (filed by someone else, 2026-12-07: the rollback, and the "log not found" panic in processLogs when the follower has compacted past the snapshot)
  - hashicorp/raft#85 issue open: related, not this bug: an older snapshot restored at startup after the newest fails to load, then "log not found"
  - hashicorp/raft#721 issue open: related, not this bug: divergent entries kept on InstallSnapshot
blocks-proof: yes
---
# raft: a follower installs a snapshot older than what its FSM has applied, and its FSM goes back

`installSnapshot` restores every snapshot of the current term whatever its last index: nothing compares
it with `lastApplied`. A follower that has applied past the leader's snapshot (its own log compacted
past it, so the leader's AppendEntries fail and it falls back to the snapshot) restores the older
state and moves `lastApplied` back: a read after `VerifyLeader` or a `Barrier` then misses a write that
completed before it (found by the dsverify-lab verification, stage 3, before 2026-11-24; reported
upstream independently as #767).

**Reproduction:** `TestInstallSnapshotRollsBackFSM` in
[`issues/hraft-installsnapshot-stale-rollback/rollback_test.go`](hraft-installsnapshot-stale-rollback/rollback_test.go)
(3 voters, a snapshot store with `FileSnapshotStore`'s semantics and `retain` 2, `TrailingLogs` 1), run by
[`issues/hraft-harness/run.sh`](hraft-harness/README.md) against hashicorp/raft@dd4346dbb127 (`main`,
2026-11-23) and v1.8.0 (`0f543c0`), go1.27.3 linux/amd64, 2026-12-08:

```
$ issues/hraft-harness/run.sh ../raft 5 hraft-installsnapshot-stale-rollback
hraft-installsnapshot-stale-rollback: 5 failed, 0 passed
    rollback_test.go:560: not linearizable: W (Put "w", index 4) completed at K (S3) before r1 began; r1 at K passed every check of readAt (barrier of term 2 applied at index 5, VerifyLeader nil, term
```

## Proof

yes: the verification fork skips a snapshot at or below `lastApplied` (fork `db9dde4`,
[`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/raft.go#L1864-L1872)),
so the FSM only moves forward. (With the deployment's one-snapshot store the restore of an older
snapshot fails to open, so the rollback needs a store that keeps two; the fork's fix makes the proof
independent of the store.)

## Notes

From dsverify-lab `examples/hraft/proof/issues/snapshot-rollback.md` (the test ported unchanged but for
the harness's import paths); it stayed there when hraft moved here (2026-11-27), so the upstream check of
2026-11-30 did not see it. At fork `4daeb61` (with `db9dde4`) it passed 20 of 20. On today's fork the test
cannot reach its schedule (it fails 5 of 5 at its step 6, "timed out waiting for L to send K its
snapshot"): Antithesis's patch R4 (`75f4feb`, "a snapshot counts as log") makes `appendEntries` accept a
previous entry at or below the follower's snapshot, so the leader never falls back to the snapshot. That
is also the lab's answer to `db9dde4`'s cost: with the index check alone, the follower acknowledges the
snapshot without installing it, the leader's AppendEntries keep failing below the follower's compacted
log, and the follower stays behind while that leader leads. A fix upstream needs both (#767 proposes only
the check).

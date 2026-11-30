---
upstream: none
checked: 2026-11-30
links:
  - hashicorp/raft#728 issue open: related (NewRaft's configuration scan on restart), a different bug
  - hashicorp/raft#741 issue open: related (appendEntries and the snapshot boundary), a different bug
  - hashicorp/raft#697 issue open, hashicorp/raft#721 issue open: related (installSnapshot keeping the log), different bugs
  - hashicorp/raft#743 pr open, hashicorp/raft#757 pr open: related (#741's predecessor check at the snapshot boundary), not this bug's new-entry index
  - hashicorp/raft#748 pr open: related, not this bug: the same state (last log index below the snapshot's) underflows `shouldSnapshot`
blocks-proof: yes
---
# raft: after a restart whose log ends below the snapshot, a delayed AppendEntries rolls the configuration back, and the server is elected and commits without a majority of the voters

`appendEntries` decides which of a request's entries are new by comparing each index with the raw
last log index, `lastLogIdx, _ := r.getLastLog()`, not with the last index the server holds, which
includes its snapshot (`getLastEntry`). A running server keeps `lastLog` at or above its snapshot,
because `installSnapshot` sets it to the snapshot's last entry. A restarted server does not:
`NewRaft` sets `lastLog` from the log store and only restores the snapshot. After an
`InstallSnapshot` that discarded the log, followed by a restart, the raw last index is below the
snapshot's. A delayed `AppendEntries` of the same term with prev = 0 (the leader's first message to
a server that joined with an empty log) is then accepted, and its configuration entries are applied
again: the server's latest configuration rolls back to the one it had when it joined. With that
configuration it campaigns, and a server that is now a non-voter grants its vote: it becomes leader,
and commits, with servers that are not a majority of the current voters.

**Expected:** entries at or below the server's last index (its snapshot's included) are not new, so
they should not be stored or applied as configuration changes again. Equivalently, `NewRaft` should
set `lastLog` to the snapshot's last entry when the log store's last index is below it, as
`installSnapshot` does.

**Impact:** a server that installs a snapshot and restarts before its next configuration change, in a
cluster that has demoted a voter since the server joined (autopilot does), while a message from when
it joined is still in flight. Partitioned with the demoted server, it is elected and commits writes
(`Apply` returns nil) that a majority of the voters never stored; that majority elects a leader
without them, and the writes are lost. Present in v1.8.0 and `main`.

**Reproduction:** `TestRestartOverSnapshotWithEmptyLogElectsWithoutMajority` in
[`issues/hraft-restart-empty-log-config-rollback/rollback_test.go`](hraft-restart-empty-log-config-rollback/rollback_test.go).
It runs one real server F; the test plays the others, delivering A's RPCs through F's transport
consumer and answering F's requests as X (a non-voter with the same log and no leader); requests to A
and B are lost. The schedule is deterministic:
1. A's log is 1: `{A, X}` (bootstrap), 2: `{A, X, F}` (AddVoter F), 3: `{A, X, F, B}` (AddVoter B),
   4: voters `{A, F, B}`, X a non-voter (DemoteVoter X). F joins with an empty log.
2. A sends F a snapshot at (4, 2) with the configuration at 4.
3. F shuts down and restarts from its stores.
4. A's first `AppendEntries` to F, of term 2, arrives late: prev = 0, entries 1-2. F's latest
   configuration becomes `{A, X, F}`.
5. F hears nothing more from A, campaigns, and X grants its vote.

Run by [`issues/hraft-harness/run.sh`](hraft-harness/README.md) against hashicorp/raft `main`
(`dd4346dbb127`, 2026-11-23), go1.27.3 linux/amd64:

```
$ issues/hraft-harness/run.sh ../raft 5 hraft-restart-empty-log-config-rollback
hraft-restart-empty-log-config-rollback: 5 failed, 0 passed
$ go test -v ./hraft-restart-empty-log-config-rollback/
    rollback_test.go:169: F's latest configuration after the delayed AppendEntries: [{Voter A A} {Voter X X} {Voter F F}]
    rollback_test.go:180: F was elected leader of term 3 with only its own vote and X's, though the voters are {A, F, B} and X is a non-voter; F then committed x (Apply returned <nil>) with only F and X storing it, so A and B, a majority, can elect A without x
--- FAIL: TestRestartOverSnapshotWithEmptyLogElectsWithoutMajority (0.62s)
```

It passes with the fix below on `main` (5 of 5) and on the verification fork (`examples/dsverify/hraft`, 3 of 3).

**Cause:** [`appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1527-L1533)
uses `getLastLog`'s raw index to find the new entries.
[`NewRaft`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L599-L602)
sets `lastLog` from the log store before restoring the snapshot, and never raises it to the
snapshot's. [`requestVote`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1701-L1706)
checks that the candidate is a voter in the voter's configuration, not that the voter is one, so a
non-voter's vote counts for a candidate whose configuration still lists it as a voter.

## Proof

yes: the proof of `appendEntries` needs the raw last index to be at least the snapshot's (otherwise the
re-processed configuration entries break `cfgFacts`, the configurations' invariant against the
protocol log). The proposed fork fix (R5's Q1 option (ii), pending coordinator-E's approval): `NewRaft`
sets `lastLog` to `(snapIdx, snapTerm)` when `lastLog.Index < snapIdx` after the restore, which makes
`lastLogIndex ≥ lastSnapshotIndex` an invariant.

## Upstream status

Searched hashicorp/raft's issues and PRs on 2026-11-28 ("snapshot restart", "lastLog", "NewRaft lastLog
snapshot index", "configuration rollback restart snapshot", "getLastLog appendEntries snapshot"): no report
of this bug. The nearest are #741 (a matching predecessor at the snapshot boundary rejected), #728, #697 and
#721, each a different bug.

## Fix (the verification fork, fix 4; approved by coordinator-E, #48)

`NewRaft`, after the snapshot restore and fix 2: if `lastLog.Index` is below the restored snapshot's index,
set `lastLog` (and `setLastLog`) to the snapshot's last entry, as `installSnapshot` does
(`examples/dsverify/hraft/api.go`). With it the test passes (3/3), and so do the other three R0 issue tests
on the fork; the fork's own `go test .` passes.

## Upstream draft

The issue text to file, by Nickolai Zeldovich (2026-11-30, from https://es.csail.mit.edu/hashicorp-raft-issues/hraft-restart-empty-log-config-rollback.md), copied unchanged (it describes the earlier, configuration-only test and needs revising for this one): [`hraft-restart-empty-log-config-rollback/upstream-issue.md`](hraft-restart-empty-log-config-rollback/upstream-issue.md). Its regression test, `TestRaft_InstallSnapshot_DelayedAppendEntries` in hashicorp/raft's own `raft_test.go`, is on branch `repro/hraft-restart-empty-log-config-rollback` of zeldovich/hashicorp-raft (head `6d2cef98eb26`). Not filed yet.

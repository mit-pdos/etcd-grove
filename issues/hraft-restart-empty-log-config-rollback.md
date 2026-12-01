---
upstream: reported
checked: 2026-11-30
links:
  - hashicorp/raft#761 issue open: this bug (filed by us, 2026-11-30)
  - hashicorp/raft#728 issue open: related (NewRaft's configuration scan on restart), a different bug
  - hashicorp/raft#741 issue open: related (appendEntries and the snapshot boundary), a different bug
  - hashicorp/raft#697 issue open, hashicorp/raft#721 issue open: related (installSnapshot keeping the log), different bugs
  - hashicorp/raft#743 pr open, hashicorp/raft#757 pr open: related (#741's predecessor check at the snapshot boundary), not this bug's new-entry index
  - hashicorp/raft#748 pr open: related, not this bug: the same state (last log index below the snapshot's) underflows `shouldSnapshot`
blocks-proof: yes
---
# raft: a delayed AppendEntries after InstallSnapshot rolls the follower's configuration back, and the follower can be elected and commit without a majority of the voters

`appendEntries` decides which of a request's entries are new by comparing each index with the raw
last log index, `lastLogIdx, _ := r.getLastLog()`, not with the last index the server holds, which
includes its snapshot (`getLastEntry`). `installSnapshot` discards a log that does not hold the
snapshot's last entry but leaves `lastLog` as it was, so a follower that joined with an empty log and
installed a snapshot has a raw last index of 0 (a restarted server whose log store ends below its
snapshot is the same: `NewRaft` sets `lastLog` from the log store). The leader's retry to such a
follower, after its first AppendEntries was rejected, has prev = 0 and the whole log; if that request is
delayed past the snapshot, the follower accepts it, stores its entries again and applies their
configurations: its latest configuration rolls back to the one it had when it joined. With that
configuration it campaigns, and a server demoted to non-voter since then grants its vote: it becomes
leader, and commits, with servers that are not a majority of the current voters.

**Expected:** entries at or below the server's last index (its snapshot's included) are not new, so
they should not be stored or applied as configuration changes again (Raft, Figure 2, AppendEntries
step 4; §7).

**Impact:** a follower that installs a snapshot while an old AppendEntries to it is still in the network
(a request queued on an old connection after the leader retried on a new one); we have seen it only in
the test. Its latest configuration (`GetConfiguration`, and what its elections and replication use)
becomes an older one than the committed configuration in its snapshot, until the next configuration
entry. If a voter has been demoted since the follower joined (autopilot does this) and the follower is
cut off from the leader together with that non-voter, the follower is elected with the non-voter's vote
and commits writes (`Apply` returns nil) that a majority of the voters never stored; that majority
keeps committing on its side, and the writes are lost. Present in v1.8.0 and `main`.

**Reproduction:** for upstream, `TestRaft_InstallSnapshot_DelayedAppendEntries` in hashicorp/raft's own
`raft_test.go` (one follower, the leader played by hand; it checks the configuration rollback; see
Upstream draft). Here, `TestDelayedAppendEntriesAfterInstallSnapshotElectsWithoutMajority` in
[`issues/hraft-restart-empty-log-config-rollback/rollback_test.go`](hraft-restart-empty-log-config-rollback/rollback_test.go)
shows the election and commit without a majority: one real server F; the test plays the leader A,
delivering RPCs through F's transport consumer, and answers F's requests as X (a non-voter with the same
log and no leader, as `requestVote` and `requestPreVote` would); requests to A and B are lost.
1. A's log is 1: `{A, X}` (bootstrap), 2: A's no-op (term 2), 3: `{A, X, F}` (AddVoter F),
   4: `{A, X, F, B}` (AddVoter B), 5: voters `{A, F, B}`, X a non-voter (DemoteVoter X). F joins with
   an empty log.
2. A sends F a snapshot at (5, 2) with the configuration at 5.
3. A's retry to F from before the snapshot arrives late: prev = 0, entries 1-3. F's latest
   configuration becomes `{A, X, F}`.
4. F hears nothing more from A, campaigns, and X grants its vote.

Run by [`issues/hraft-harness/run.sh`](hraft-harness/README.md) against hashicorp/raft `main`
(`dd4346dbb127`, 2026-11-23), go1.27.3 linux/amd64:

```
$ issues/hraft-harness/run.sh ../raft 5 hraft-restart-empty-log-config-rollback
hraft-restart-empty-log-config-rollback: 5 failed, 0 passed
$ go test -v ./hraft-restart-empty-log-config-rollback/
    rollback_test.go:161: F's latest configuration after the delayed AppendEntries: [{Voter A A} {Voter X X} {Voter F F}]
    rollback_test.go:172: F was elected leader of term 3 with only its own vote and X's, though the voters are {A, F, B} and X is a non-voter; F then committed x (Apply returned <nil>) with only F and X storing it, so A and B, a majority, can elect A without x
--- FAIL: TestDelayedAppendEntriesAfterInstallSnapshotElectsWithoutMajority (0.88s)
```

It passes on the verification fork (`examples/dsverify/hraft`, 3 of 3).

**Cause:** [`appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1527-L1533) uses `getLastLog`'s raw index to find the new
entries; [`installSnapshot`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1959-L1971) discards the log without raising `lastLog`, and
[`NewRaft`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L599-L602) sets `lastLog` from the log store before restoring the snapshot.
[`requestVote`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1701-L1706) checks that the candidate is a voter in the voter's
configuration, not that the voter is one, so a non-voter's vote counts for a candidate whose
configuration still lists it as a voter.

**Possible fix** (the verification fork): set `lastLog` to the snapshot's last entry when
`installSnapshot` discards the log ([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L1985-L1990)), and in `NewRaft` when the log
store ends below the restored snapshot ([`api.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/api.go#L604-L611)).

## Proof

yes: the proof of `appendEntries` needs the raw last index to be at least the snapshot's (otherwise the
re-processed configuration entries break `cfgFacts`, the configurations' invariant against the
protocol log). The proposed fork fix (R5's Q1 option (ii), pending coordinator-E's approval): `NewRaft`
sets `lastLog` to `(snapIdx, snapTerm)` when `lastLog.Index < snapIdx` after the restore, which makes
`lastLogIndex ≥ lastSnapshotIndex` an invariant.

## Upstream status

Searched hashicorp/raft's issues and PRs on 2026-11-28 and 2026-11-30: no report of this bug. The nearest are
#741 (a matching predecessor at the snapshot boundary rejected), #728, #697 and #721, each a different bug.

## Fix (the verification fork)

`installSnapshot` sets `lastLog` to the snapshot's last entry when it discards the log, and `NewRaft`, after
the snapshot restore, raises `lastLog` to the snapshot's last entry when the log store ends below it (fix 4)
(`examples/dsverify/hraft/raft.go`, `api.go`). With them the test here passes (3/3).

## Upstream draft

The issue text to file: [`hraft-restart-empty-log-config-rollback/upstream-issue.md`](hraft-restart-empty-log-config-rollback/upstream-issue.md), first drafted by Nickolai
Zeldovich, revised 2026-11-30 after review. Its regression test, `TestRaft_InstallSnapshot_DelayedAppendEntries` in hashicorp/raft's own `raft_test.go`,
is on branch `repro/hraft-restart-empty-log-config-rollback` of upamanyus/hashicorp-raft (`9b5a8fb12d15`: Nickolai's commit, plus one giving the leader's log a reachable history: bootstrap, no-op, AddVoter); `go test -run '^TestRaft_InstallSnapshot_DelayedAppendEntries$' .` there
fails on `main`. Filed as hashicorp/raft#761 on 2026-11-30.

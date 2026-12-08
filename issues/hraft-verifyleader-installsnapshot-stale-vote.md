---
upstream: none
checked: 2026-12-08
links:
  - hashicorp/raft#725 issue open: related, not this bug: VerifyLeader counts non-voters' responses (who is counted, not when the counted request was sent)
  - hashicorp/raft#763 issue open: related, not this bug: a leader that removed itself counts its own vote
blocks-proof: yes
---
# raft: `VerifyLeader` counts a follower's response to an InstallSnapshot sent before it was called, so a deposed leader confirms itself and serves a stale read

When an InstallSnapshot to a follower succeeds, the leader counts the response as that follower's vote
for every pending `VerifyLeader`, whenever the snapshot was sent. A leader that has been cut off, while
the others elect a new leader that commits writes, can still get `VerifyLeader` = nil from the delayed
response to a snapshot it sent before: a read of its FSM after `VerifyLeader` then misses a write that
completed before the read began.

**Expected:** `VerifyLeader` should return nil only if a quorum confirmed the leader after it was called
(its [doc comment](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L928-L931):
"ensure this peer is still the leader"), which is what verify-then-read (Consul's `consistentRead`) relies on.

**Impact:** clusters that send snapshots to lagging followers (any follower that falls behind the
leader's `TrailingLogs`), a network that delays the snapshot's response, and a leader that is partitioned
meanwhile: a stale read through `VerifyLeader`. Three voters suffice. Present in v1.8.0 and `main`.

**Reproduction:** `TestVerifyLeaderStaleSnapshotVote` in
[`issues/hraft-verifyleader-installsnapshot-stale-vote/snapshot_test.go`](hraft-verifyleader-installsnapshot-stale-vote/snapshot_test.go)
(exported API only: 3 voters, a user `Transport` around the harness's in-process one that delays the
snapshot's response and holds heartbeats while the test asks), run by
[`issues/hraft-harness/run.sh`](hraft-harness/README.md) against hashicorp/raft@dd4346dbb127 (`main`,
2026-11-23) and v1.8.0 (`0f543c0`), go1.27.3 linux/amd64, 2026-12-08 (5 of 5 fail on each; 5 of 5 pass
on the fork):

```
$ issues/hraft-harness/run.sh ../raft 5 hraft-verifyleader-installsnapshot-stale-vote
hraft-verifyleader-installsnapshot-stale-vote: 5 failed, 0 passed
    snapshot_test.go:448: stale read: S1's FSM, read after VerifyLeader, holds "w5"; the write of v2 through S3 completed before the read began (Dec  8 07:21:57.889911)
```

**Cause:** [`sendLatestSnapshot`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L374-L378)
calls `s.notifyAll(true)` on a successful response, which votes for every verify future registered with
that follower, including ones registered after the request was sent. (The same pattern in the
heartbeat and AppendEntries paths is
[`hraft-verifyleader-stale-heartbeat-vote`](hraft-verifyleader-stale-heartbeat-vote.md).)

## Proof

yes: the verification fork answers verify futures only from heartbeats sent after they were registered,
and `sendLatestSnapshot` no longer votes (fork `4daeb61`,
[`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L389-L392));
`hraft_nocrash_robust`'s `VerifyLeader` reads need it.

## Fix

Not on a branch. The fork's fix removes the vote from `sendLatestSnapshot` (a successful snapshot still
updates `nextIndex`, `matchIndex` and the last contact); a pending verify is answered by the follower's
next heartbeat, which `verifyLeader` triggers. It depends on the heartbeat fix of
[`hraft-verifyleader-stale-heartbeat-vote`](hraft-verifyleader-stale-heartbeat-vote.md) to be complete.

## Notes

From dsverify-lab `examples/hraft/proof/issues/snapshot-stale-vote.md` (stage 3; the test ported
unchanged but for the harness's import paths). Never checked upstream until 2026-12-08: it stayed in the
lab when hraft moved here.

## Upstream draft

The issue text to file: [`hraft-verifyleader-installsnapshot-stale-vote/upstream-issue.md`](hraft-verifyleader-installsnapshot-stale-vote/upstream-issue.md), written 2026-12-08 in the form of
the five filed on 2026-11-30 (#760-#764). Its regression test, `TestRaft_VerifyLeader_StaleSnapshotResponse` in hashicorp/raft's own `raft_test.go`
(upstream's test tools only), is on branch `repro/hraft-verifyleader-installsnapshot-stale-vote` of upamanyus/hashicorp-raft (`ccb0344df161`, one commit on
`main` dd4346d); `go test -run '^TestRaft_VerifyLeader_StaleSnapshotResponse$' .` there fails 10 of 10 on `main` (go1.27.3 linux/amd64), and passes 10 of
10 with the fork's fix ported onto it. Not filed yet.

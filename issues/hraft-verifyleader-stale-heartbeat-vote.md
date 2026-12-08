---
upstream: none
checked: 2026-12-08
links:
  - hashicorp/raft#666 issue open: related, not this bug: the heartbeat's response term is not checked, so a stale leader keeps its lease (quotes the same notifyAll; about the lease, reported as liveness)
  - hashicorp/raft#108 issue closed: related, not this bug: the lease clock starts when a response arrives, not when its request was sent
  - hashicorp/raft#603 issue closed: related question (consistent reads), not this bug
blocks-proof: yes
---
# raft: `VerifyLeader` counts responses to heartbeats and AppendEntries sent before it was called, so a deposed leader confirms itself and serves a stale read

A follower's success response to a heartbeat or AppendEntries that was already in flight when
`VerifyLeader` was called counts as a vote for it. A leader that has been cut off, while the others elect
a new leader that commits a write, can get `VerifyLeader` = nil from such delayed responses: a read of its
FSM after `VerifyLeader` then misses a write that completed before the read began.

**Expected:** `VerifyLeader` should return nil only if a quorum confirmed the leader after it was called
(its [doc comment](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L928-L931):
"ensure this peer is still the leader"; Raft's read-only queries, Ongaro's dissertation 6.4 step 3: a
fresh round of heartbeats), which is what verify-then-read (Consul's `consistentRead`) relies on.

**Impact:** any cluster with a network that can delay a response by about the time an election and a
write take (a heartbeat response is accepted however late), and a leader partitioned meanwhile: a stale
read through `VerifyLeader`. Three voters suffice; a long `HeartbeatTimeout` widens the window. Present in
v1.8.0 and `main`.

**Reproduction:** `TestVerifyLeaderStaleVote` in
[`issues/hraft-verifyleader-stale-heartbeat-vote/verify_test.go`](hraft-verifyleader-stale-heartbeat-vote/verify_test.go)
(exported API only: 3 voters, a user `Transport` around the harness's in-process one that delays one
heartbeat response), run by [`issues/hraft-harness/run.sh`](hraft-harness/README.md) against
hashicorp/raft@dd4346dbb127 (`main`, 2026-11-23) and v1.8.0 (`0f543c0`), go1.27.3 linux/amd64,
2026-12-08 (5 of 5 fail on each; 5 of 5 pass on the fork):

```
$ issues/hraft-harness/run.sh ../raft 5 hraft-verifyleader-stale-heartbeat-vote
hraft-verifyleader-stale-heartbeat-vote: 5 failed, 0 passed
    verify_test.go:345: stale read: S1's FSM, read after VerifyLeader, holds "v1"; the write of v2 through S2 completed before the read began (Dec  8 07:22:56.422360)
```

**Cause:** [`verifyLeader`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L966-L989)
registers the future with every follower's replication state and wakes the heartbeat goroutines, but
the votes come from the next response, whenever its request was sent:
[`heartbeat`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L412-L437)
calls `s.notifyAll(resp.Success)` on the response to the heartbeat it was already waiting for, and
[`updateLastAppended`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L655-L665)
calls `s.notifyAll(true)` after any successful AppendEntries.

## Proof

yes: the verification fork answers a verify future only with the response to a heartbeat sent after the
future was registered (fork `d660d8b`,
[`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L426-L440)),
and `updateLastAppended` no longer votes
([`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L689-L690));
`hraft_nocrash_robust`'s `VerifyLeader` reads need it.

## Fix

Not on a branch. The fork's fix: the heartbeat goroutine takes the pending futures out of `s.notify`
before it sends, answers them with that heartbeat's response (and puts them back if the call fails), and
`updateLastAppended` no longer votes. The InstallSnapshot path needs the same
([`hraft-verifyleader-installsnapshot-stale-vote`](hraft-verifyleader-installsnapshot-stale-vote.md)).

## Notes

From dsverify-lab `examples/hraft/proof/issues/verify-stale-vote.md` (stage 2; the test ported unchanged
but for the harness's import paths). Never checked upstream until 2026-12-08: it stayed in the lab when
hraft moved here.

## Upstream draft

The issue text to file: [`hraft-verifyleader-stale-heartbeat-vote/upstream-issue.md`](hraft-verifyleader-stale-heartbeat-vote/upstream-issue.md), written 2026-12-08 in the form of
the five filed on 2026-11-30 (#760-#764). Its regression test, `TestRaft_VerifyLeader_StaleHeartbeat` in hashicorp/raft's own `raft_test.go`
(upstream's test tools only), is on branch `repro/hraft-verifyleader-stale-heartbeat-vote` of upamanyus/hashicorp-raft (`461830200fbb`, one commit on
`main` dd4346d); `go test -run '^TestRaft_VerifyLeader_StaleHeartbeat$' .` there fails 10 of 10 on `main` (go1.27.3 linux/amd64), and passes 10 of
10 with the fork's fix ported onto it. Not filed yet.

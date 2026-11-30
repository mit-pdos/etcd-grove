---
upstream: reported
checked: 2026-11-30
links:
  - hashicorp/raft#763 issue open: this bug (filed by us, 2026-11-30)
  - hashicorp/raft#725 issue open: related, not this bug: non-voters' responses counted (this one is the leader's own vote)
  - hashicorp/raft#740 pr open: #725's fix; it does not change the leader's own vote
blocks-proof: yes
---
# raft: `VerifyLeader` counts the leader's own vote after it removed itself, so its consistent read is stale

A leader that has appended its own `RemoveServer` (not yet committed) is not a voter of its latest
configuration, but `VerifyLeader` still counts its vote: with four voters and the leader removing
itself (quorum two of the three left), its own vote and one voter's heartbeat response confirm it,
while the two other voters have elected a newer leader that acknowledges writes. A read served after
`VerifyLeader` misses them. A `DemoteVoter` of the leader leaves it in the same state (shown by the harness test below, not by the upstream test).

**Expected:** `VerifyLeader` should succeed only when a quorum of the latest configuration's voters
confirms the leader, as the commitment and the lease check count: it exists "to prevent returning
stale data from the FSM after the peer has lost leadership"
([`api.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L928-L930)).

**Impact:** a user that reads its FSM after `VerifyLeader` (Consul's consistent reads) while the leader
removes itself; the window lasts until the removing entry commits or the lease steps the leader down.
With default timeouts the lease check steps the leader down about one `LeaderLeaseTimeout` after it
stops hearing from a quorum, so the others must elect within that time; the window grows when their
responses to the leader are delayed rather than lost, or when the leader's lease is longer than their
election timeout (as in the tests). Not fixed by #740 (#725), which skips non-voters among the
followers' responses: the leader is not among them. Present in v1.8.0 and `main`.

**Reproduction:** for upstream, `TestRaft_VerifyLeader_RemovedLeader` in hashicorp/raft's own
`raft_test.go` (`MakeCluster` with four servers, two followers' responses dropped; see Upstream draft).
Here, `TestVerifyLeaderSelfVoteRemoved` and `TestVerifyLeaderSelfVoteDemoted` in
[`issues/hraft-verifyleader-removed-leader-self-vote/selfvote_test.go`](hraft-verifyleader-removed-leader-self-vote/selfvote_test.go)
show the stale read (for both `RemoveServer` and `DemoteVoter`), run by
[`issues/hraft-harness/run.sh`](hraft-harness/README.md) against hashicorp/raft@dd4346dbb127 (`main`,
2026-11-23) and v1.8.0 (`0f543c0`), go1.27.3 linux/amd64:

```
$ issues/hraft-harness/run.sh ../raft 5 hraft-verifyleader-removed-leader-self-vote
hraft-verifyleader-removed-leader-self-vote: 10 failed, 0 passed
    selfvote_test.go:355: stale read, not linearizable: W (Put "w") was acknowledged by S4, leader of term 3, before r began; r at L (S1), which had appended its own RemoveServer and so is not a voter of its latest configuration, passed every check of readAt way 2 (barrier of term 2 applied, VerifyLeader nil, term unchanged)
```

**Cause:** [`verifyLeader`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L966-L975) starts every verify with `v.votes = 1` whatever the
leader's suffrage in its latest configuration (the [lease check](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1047-L1054) counts the
leader only if it is a voter); the leader steps down only once the entry removing it
[commits](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L792-L800).

**Possible fix** (the verification fork): start the count at 1 only if the leader is a voter of its
latest configuration ([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L922-L928)).

## Proof

yes: the verification fork counts the leader's vote only if it is a voter of its latest
configuration (fork `4bb3955`, `examples/dsverify/hraft/raft.go`'s `verifyLeader`).

## Upstream draft

The issue text to file: [`hraft-verifyleader-removed-leader-self-vote/upstream-issue.md`](hraft-verifyleader-removed-leader-self-vote/upstream-issue.md), first drafted by Nickolai
Zeldovich, revised 2026-11-30 after review. Its regression test, `TestRaft_VerifyLeader_RemovedLeader` in hashicorp/raft's own `raft_test.go`,
is on branch `repro/hraft-verifyleader-removed-leader-self-vote` of upamanyus/hashicorp-raft (`e75738568b5e`: Nickolai's commit, plus one giving the leader a valid configuration for its longer lease); `go test -run '^TestRaft_VerifyLeader_RemovedLeader$' .` there
fails on `main`. Filed as hashicorp/raft#763 on 2026-11-30.

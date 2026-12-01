---
upstream: reported
checked: 2026-11-30
links:
  - hashicorp/raft#762 issue open: this bug (filed by us, 2026-11-30)
  - hashicorp/raft#727 issue open: related, not this bug: a leadership transfer to a non-voter
  - hashicorp/raft#759 issue open: related: a candidate from a leadership transfer does not step down on an AppendEntries of its own term, reported for its disruption; its proposed fix keeps that exemption until electSelf advances the term, so it does not block this reproduction (the configuration entry arrives during the pre-vote)
  - hashicorp/raft#758 issue open: related, not this bug: a delayed TimeoutNow (no term) forces any server to campaign
blocks-proof: yes
---
# raft: a candidate counts its votes against the voters it had before its pre-vote, and can win with a minority of the voters it asks

`runCandidate` fixes the number of votes it needs before the pre-vote, but asks for votes from the
configuration latest when the election starts. A candidate that received `TimeoutNow` during its
pre-vote accepts AppendEntries of its own term without stepping down, and can store a configuration
entry meanwhile (`AddVoter`: five voters become six). It then wins with three votes of six, while the
three other servers of the five-voter configuration elect one of them in the same term.

**Expected:** a candidate should win only with a majority of the voters it asked, the latest
configuration's ([`configuration.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/configuration.go#L152-L153); Raft §5.2: election safety).

**Impact:** a leadership transfer that the leader gives up on (it times out at the leader), and a voter added while the transfer's target is
still in its pre-vote, with a network that loses the leader's AppendEntries to the target for a while
and then delivers them again: two leaders in one term. The window is the target's pre-vote (a
randomized one to two `ElectionTimeout`s with default timeouts). If the partition heals while the
stale leader still holds its lease, a write the other leader acknowledged can be lost
(`TestCandidateStaleQuorumLostWrite` below). The missing step-down is reported upstream as #759 (whose proposed fix keeps it during the pre-vote, so does not block this), for
the disruption it causes. Present in v1.8.0 and `main`.

**Reproduction:** for upstream, `TestRaft_CandidateQuorumAfterConfigurationChange` in hashicorp/raft's
own `raft_test.go` (one real server, the others played by hand; see Upstream draft). Here,
`TestCandidateStaleQuorum` and `TestCandidateStaleQuorumLostWrite` in
[`issues/hraft-candidate-stale-quorum/stalequorum_test.go`](hraft-candidate-stale-quorum/stalequorum_test.go)
run six real servers over an in-process transport (names: C = `c`, L = `n1`, S6 = `n5`, S3..S5 =
`n2`..`n4` in the upstream test; term t+1 is its term 2); the second continues the schedule: the other
leader of the term commits `x`, the partition heals one way, and the candidate's leadership commits `y`
and overwrites `x`. Run by [`issues/hraft-harness/run.sh`](hraft-harness/README.md) against
hashicorp/raft@dd4346dbb127 (`main`, 2026-11-23), go1.27.3 linux/amd64:

```
$ issues/hraft-harness/run.sh ../raft 5 hraft-candidate-stale-quorum
hraft-candidate-stale-quorum: 10 failed, 0 passed
    stalequorum_test.go:580: election safety violated: servers [2 3] were each leader of term 3. S2 won with three votes (its own, S1's and S6's), counted against the quorum of O = {S1..S5} (three) co
$ go test -run 'LostWrite$' -v ./hraft-candidate-stale-quorum/
    stalequorum_test.go:603: S3's Apply(x) returned nil: x applied at index 8 by S3 and S4
    stalequorum_test.go:624: not linearizable (lost write): S3's Apply(x) returned nil in term 3 before y was submitted; C (S2), leader of the same term, then committed y at index 9 (Apply returned nil) and a read at C after VerifyLeader returned nil does not see x. x is applied only at [S3@8 S4@8]; S3, S4, S5's logs now hold C's entries, without x
--- FAIL: TestCandidateStaleQuorumLostWrite (13.57s)
```

Both pass on the verification fork (`examples/dsverify/hraft`: `0 failed, 6 passed` for 3 runs).

**Cause:** [`runCandidate`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L317)'s `votesNeeded := r.quorumSize()` is computed once, before
the pre-vote; [`electSelf`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1999) asks the voters of the configuration latest after it, and
[`appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1480) does not make a candidate from a leadership transfer step down for
an AppendEntries of its own term.

**Possible fix** (the verification fork): recompute `votesNeeded` when the pre-vote is won, just
before `electSelf` ([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L330-L335)).

## Proof

yes: the verification fork recomputes `votesNeeded` from the latest configuration after the pre-vote
(fork `02f88d5`, `examples/dsverify/hraft/raft.go`'s `runCandidate`).

## Upstream draft

The issue text to file: [`hraft-candidate-stale-quorum/upstream-issue.md`](hraft-candidate-stale-quorum/upstream-issue.md), first drafted by Nickolai
Zeldovich, revised 2026-11-30 after review. Its regression test, `TestRaft_CandidateQuorumAfterConfigurationChange` in hashicorp/raft's own `raft_test.go`,
is on branch `repro/hraft-candidate-stale-quorum` of upamanyus/hashicorp-raft (`5e61618cced3`: Nickolai's commit, plus one making the hand-played vote and pre-vote replies match a real server's); `go test -run '^TestRaft_CandidateQuorumAfterConfigurationChange$' .` there
fails on `main`. Filed as hashicorp/raft#762 on 2026-11-30.

Title: A candidate counts its votes against the voters it had before its pre-vote, and can win with a minority of the voters it asks

With pre-vote enabled (the default), a candidate whose configuration grows during its pre-vote becomes leader with
three votes of six voters, at `main` (dd4346d), go1.27.3 linux/amd64:

1. Server `c` and `n1`..`n4` are the voters; `n1` leads term 1.
2. `c` stops hearing from `n1`, becomes a candidate and sends pre-vote requests for term 2.
3. `n1` calls `LeadershipTransferToServer(c)`; its `TimeoutNow` reaches `c` during the pre-vote.
4. The transfer times out at `n1`, which calls `AddVoter(n5)`. `c` appends that configuration entry, still a
   candidate in term 1.
5. `n2` and `n3` grant the pre-vote. `c` asks the six voters for votes in term 2; `n1` and `n5` grant, `n2`, `n3`
   and `n4` refuse, and `c` becomes leader.

`n2`, `n3` and `n4`, which never received the entry adding `n5`, can elect `n2` in term 2 with three votes of their five
voters: two leaders in one term.

`c` should become leader only with votes from a majority of the voters it asks, four of six (Raft,
§5.2: election safety; Ongaro's dissertation, §4.1: a server uses the latest configuration in its log).

[`runCandidate`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L317) computes `votesNeeded` once, from the configuration before the pre-vote, and
[counts the election's votes against it](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L381). When the pre-vote is won, [`electSelf`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L356) asks the
voters of the [latest configuration](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L2038-L2039), which can differ: after the `TimeoutNow`, the
[check in `appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1480) does not make a candidate from a leadership transfer step down for an
AppendEntries of its own term, so `c` stores the entry adding `n5` while it is in its pre-vote.

That missing step-down is #759, which reports it for the disruption it causes. Fixing #759 would block this
schedule, but not the stale `votesNeeded`: the votes should be counted against the configuration whose voters
`electSelf` asks.

`TestRaft_CandidateQuorumAfterConfigurationChange`
([`raft_test.go`](https://github.com/zeldovich/hashicorp-raft/blob/repro/hraft-candidate-stale-quorum/raft_test.go#L2356-L2438)) runs these
steps on one server, answering its RPCs by hand. On `main` (dd4346d) it fails:

```
--- FAIL: TestRaft_CandidateQuorumAfterConfigurationChange (1.11s)
    raft_test.go:2436:
        	Error:      	Condition satisfied
        	Test:       	TestRaft_CandidateQuorumAfterConfigurationChange
        	Messages:   	c became leader of term 2 with three votes of six voters
```

A cluster where a leadership transfer times out and a voter is added while the transfer's target is
still in its pre-vote. Rare: the target must have started its pre-vote before the `TimeoutNow` arrived, and the
pre-vote must outlast the transfer's timeout.

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

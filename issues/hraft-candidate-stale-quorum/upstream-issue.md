Title: A candidate counts its votes against the voters it had before its pre-vote, and can win with a minority of the voters it asks

With pre-vote enabled (the default), a candidate whose configuration grows during its pre-vote becomes leader with
three votes of six voters, at `main` (dd4346d), go1.27.3 linux/amd64:

1. Server `c` and `n1`..`n4` are the voters; `n1` leads term 1.
2. `n1`'s AppendEntries to `c`, `n2`, `n3` and `n4` are lost for a while (its link to `n5`, a new server, works).
   `c` times out first, becomes a candidate and sends pre-vote requests for term 2; they are held up in the
   network.
3. `n1` calls `LeadershipTransferToServer(c)`; its `TimeoutNow` reaches `c` during the pre-vote.
4. The transfer times out at `n1`, which calls `AddVoter(n5)`. The entry reaches only `c` and `n5`; `c` appends it,
   still a candidate in term 1.
5. `n2` and `n3`, which have no leader, grant the pre-vote. `c` asks the six voters for votes in term 2; `n1` and
   `n5` grant (the request is from a leadership transfer), `n2`, `n3` and `n4` refuse, and `c` becomes leader.

`n2`, `n3` and `n4`, which never received the entry adding `n5`, can elect `n2` in term 2 with three votes of their five
voters: two leaders in one term.

`c` should become leader only with votes from a majority of the voters it asks, four of six (Raft §5.2: election
safety; Ongaro's dissertation §4.1: a server uses the latest configuration in its log).

[`runCandidate`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L317) computes `votesNeeded` once, from the configuration before the pre-vote, and
[counts the election's votes against it](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L381). When the pre-vote is won, [`electSelf`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L356) asks the
voters of the [latest configuration](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L2038-L2039), which can differ: after the `TimeoutNow`, the
[check in `appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1480) does not make a candidate from a leadership transfer step down for an
AppendEntries of its own term, so `c` stores the entry adding `n5` while it is in its pre-vote. That missing
step-down is #759, reported for the disruption it causes; fixing it would block this schedule, but not the stale
`votesNeeded`.

`TestRaft_CandidateQuorumAfterConfigurationChange`
([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/5e61618cced3fa4920f26c1cdbba24424577a99d/raft_test.go#L2356-L2444)) runs these
steps on one server, answering its RPCs by hand as the other servers would. On `main` (dd4346d) it fails:

```
--- FAIL: TestRaft_CandidateQuorumAfterConfigurationChange (0.58s)
    raft_test.go:2442:
        	Error:      	Condition satisfied
        	Test:       	TestRaft_CandidateQuorumAfterConfigurationChange
        	Messages:   	c became leader of term 2 with three votes of six voters
```

This needs a leadership transfer that times out and a voter added while the transfer's target is still in its
pre-vote, with a network that loses the leader's AppendEntries to the target for a while and then delivers them
again. With the default, uniform timeouts the window is the target's pre-vote, a randomized one to two
`ElectionTimeout`s; the test lengthens it (`ElectionTimeout` 10 s at `c`) to make the schedule deterministic.

A possible fix, from a formally verified fork of this library: recompute `votesNeeded` from the latest
configuration when the pre-vote is won, just before `electSelf`
([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L330-L335)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

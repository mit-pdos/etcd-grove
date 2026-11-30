Title: A candidate counts its votes against the voters it had before its pre-vote, and can win with a minority of the voters it asks

With pre-vote enabled (the default), a candidate whose configuration grows during its pre-vote can become leader with
three votes of six voters:

1. `c` and `n1`..`n4` are the voters; `n1` leads term 1.
2. `n1`'s AppendEntries to `c`, `n2`, `n3` and `n4` are lost for a while. `c` times out first and becomes a
   candidate, still in term 1 until it wins the pre-vote; it sets `votesNeeded` to three (a majority of its five
   voters) and sends pre-vote requests for term 2, which are delayed.
3. Independently, `n1` is asked to transfer leadership to `c` (`LeadershipTransferToServer(c)`). Its `TimeoutNow`
   arrives while `c` is already in its own pre-vote: `c` stays in that candidacy, now with the leadership-transfer
   flag set, and since its pre-vote requests are still delayed, it does not win within the transfer's time limit.
4. `n1`, still leader after an `ElectionTimeout`, gives up on the transfer (the future returns "leadership transfer
   timeout") and calls `AddVoter(n5)`. The entry reaches only `c` and `n5`; `c`, still a candidate in term 1, appends it, so
   its latest configuration has six voters (a majority is four).
5. `n2` and `n3` (no leader) grant the pre-vote. `c` asks the six voters for votes; `n1` and `n5` grant (it is a
   leadership transfer), `n2`..`n4` refuse. With its own, `c` has three votes. It checks them against `votesNeeded`,
   which it set to three in step 2 and does not recompute now that it has six voters: `3 >= 3`, so it becomes
   leader.

`n2`..`n4`, without the entry adding `n5`, can elect `n2` in the same term with three of their five voters: two
leaders in one term. `c` should need four of the six voters it asks, a majority of its latest configuration
([`configuration.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/configuration.go#L152-L153); Raft §5.2).

[`runCandidate`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L317) computes `votesNeeded` once, before the pre-vote, and
[counts the votes against it](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L381), while [`electSelf`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L356) asks the voters of the
[latest configuration](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L2038-L2039). They differ here because, after a `TimeoutNow`,
[`appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1480) does not make the candidate step down for an AppendEntries of its own term
(a pre-vote does not change the candidate's term), yet stores its entries and configuration as it would at a
follower, so the candidacy goes on with the new configuration.
That missing step-down is #759 (reported for the disruption it causes); fixing it would block this schedule but not
the stale `votesNeeded`.

`TestRaft_CandidateQuorumAfterConfigurationChange`
([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/5e61618cced3fa4920f26c1cdbba24424577a99d/raft_test.go#L2356-L2444))
runs these steps on one server, answering its RPCs as the other servers would. On `main` (dd4346d, go1.27.3
linux/amd64) it fails (output trimmed):

```
--- FAIL: TestRaft_CandidateQuorumAfterConfigurationChange (0.58s)
    raft_test.go:2442:
        	Error:      	Condition satisfied
        	Messages:   	c became leader of term 2 with three votes of six voters
```

It needs a leadership transfer that the leader gives up on and a voter added during the target's pre-vote, with a network that
loses the leader's AppendEntries to the target for a while. With default timeouts the window is the target's
pre-vote (one to two `ElectionTimeout`s); the test lengthens it (`ElectionTimeout` 10 s at `c`) to be deterministic.

A possible fix, from a formally verified fork of this library: recompute `votesNeeded` when the pre-vote is won,
just before `electSelf`
([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L330-L335)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

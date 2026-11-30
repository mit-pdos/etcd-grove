Title: A candidate counts its votes against the voters it had before its pre-vote, and can win with a minority of the voters it asks

A candidate fixes how many votes it needs when it starts its pre-vote. If its configuration grows before the
election, it still uses the old number, and can become leader without a majority of the voters it asks. In the test:

1. `c` and `n1`..`n4` are the voters; `n1` leads term 1.
2. `c`, `n2`, `n3` and `n4` stop hearing from `n1`. `c` becomes a candidate first; it needs three votes (of five
   voters) and sends pre-vote requests, which are delayed.
3. `n1` is asked to transfer leadership to `c`. Its `TimeoutNow` reaches `c`, but `c` does not win in time, so `n1`
   gives up on the transfer and calls `AddVoter(n5)`.
4. `c` receives the entry adding `n5`, so it now has six voters.
5. `c` wins its pre-vote (`n2` and `n3` grant) and asks the six voters; `n1` and `n5` vote for it (the request is
   marked as a leadership transfer), `n2`..`n4` refuse. With its own, three votes meet the three it needed in step 2,
   and `c` becomes leader.

`c` should need four votes, a majority of its latest configuration
([`configuration.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/configuration.go#L152-L153)).
Meanwhile `n2`..`n4`, which never received the entry adding `n5`, can elect `n2` in the same term with three of their
five voters: two leaders in one term (Raft §5.2).

[`runCandidate`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L317)
computes `votesNeeded` once and never recomputes it, while
[`electSelf`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L2038-L2039)
asks the voters of the latest configuration. The configuration can change mid-candidacy because the `TimeoutNow`
marks `c`'s candidacy as a leadership transfer, and
[`appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1480)
does not make such a candidate step down for an AppendEntries of its own term (`c` is still in term 1 during its
pre-vote), but still stores its entries. The exemption protects a transfer from the old leader's in-flight
heartbeats. The fix proposed in #759 keeps the exemption until `electSelf` advances the term, so that fix would not
prevent this bug: in the steps above, the `AddVoter` entry reaches `c` before `electSelf`. The window is long here
because `c` was already in a pre-vote when the `TimeoutNow` arrived, and `timeoutNow` does not start a new election.

`TestRaft_CandidateQuorumAfterConfigurationChange`
([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/5e61618cced3fa4920f26c1cdbba24424577a99d/raft_test.go#L2356-L2444))
runs `c` and plays the other servers by hand. On `main` (dd4346d, go1.27.3 linux/amd64) it fails (output trimmed):

```
--- FAIL: TestRaft_CandidateQuorumAfterConfigurationChange (0.58s)
    raft_test.go:2442:
        	Error:      	Condition satisfied
        	Messages:   	c became leader of term 2 with three votes of six voters
```

It needs a leadership transfer that fails and a voter added during the target's pre-vote, which with default
timeouts lasts one to two `ElectionTimeout`s (the test lengthens it to be deterministic).

A possible fix, from a formally verified fork of this library: recompute `votesNeeded` when the pre-vote is won,
just before `electSelf`
([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L330-L335)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

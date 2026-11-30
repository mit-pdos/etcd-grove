Title: VerifyLeader succeeds at a leader that removed itself after another leader was elected

A leader that removes itself keeps leading until the removal commits. During that time, `VerifyLeader` still counts
the leader's own vote, even though the leader is no longer a voter. So `VerifyLeader` can succeed after another
leader has been elected. In the test, there are four voters: L, V, A and B. L leads term 2.

1. L removes itself. L's latest configuration is now V, A and B, with a quorum of two. L has no vote in it, but L
   keeps leading until the removal commits
   ([`raft.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L795-L800)).
2. A and B append the removal. Their responses to L are lost, so the removal does not commit.
3. A and B are cut off from L and V. They elect a leader of term 3, which commits a new entry.
4. L does not hear about term 3. It is still in the `Leader` state of term 2.
5. `VerifyLeader` at L returns nil. L counts its own vote and V's response, which makes two.

A read of L's FSM after step 5 misses the entry committed in step 3. `VerifyLeader` should fail here. Its purpose is
"to prevent returning stale data from the FSM after the peer has lost leadership"
([`api.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L928-L930)).

[`verifyLeader`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L966-L975)
always starts its count with `v.votes = 1`. It does not check whether the leader is a voter of the latest
configuration. The [lease check](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1047-L1054)
does check this. The same problem occurs when the removal leaves a single voter: `VerifyLeader` then succeeds at once.
It also occurs when the leader is demoted with `DemoteVoter`, which this test does not cover. #740 does not fix this
bug. It skips non-voting followers, and the leader is not a follower.

`TestRaft_VerifyLeader_RemovedLeader`
([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/e75738568b5ef3b06171a90900b221c8732394ab/raft_test.go#L2173-L2253))
runs these steps. It drops A's and B's responses, and it gives L one-second timeouts so that L keeps leading while A
and B elect. On `main` (dd4346d, go1.27.3 linux/amd64) it fails:

```
--- FAIL: TestRaft_VerifyLeader_RemovedLeader (0.79s)
    raft_test.go:2250: VerifyLeader succeeded at server-e3952a23-c50e-d067-9e73-7046b095e477 in term 2 after server-38bfd71d-32b0-4986-236e-a510dab61211 was elected in term 3 and committed an entry
```

The bug needs the leader to keep leading after the other voters move on. With default timeouts, the leader's lease
check steps it down about one `LeaderLeaseTimeout` after it stops hearing from a quorum. The window is longer when
the other voters' responses are delayed rather than lost, or when the leader's lease is longer than their election
timeout, as in the test. Transferring leadership before removing the leader avoids the bug. v1.8.0 has it too.

A possible fix, from a formally verified fork of this library: start the count at 1 only if the leader is a voter of
its latest configuration
([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L922-L928)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

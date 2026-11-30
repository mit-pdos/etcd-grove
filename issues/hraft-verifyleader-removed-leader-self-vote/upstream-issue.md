Title: VerifyLeader succeeds at a leader that removed itself after another leader was elected

A leader that has removed itself, before the removal commits, still counts its own vote in `VerifyLeader`, though it
is not a voter of its latest configuration. So `VerifyLeader` can succeed after another leader has been elected. In
the test, with four voters L, V, A and B and L leading term 2:

1. L removes itself. The change takes effect at L when it is appended: L's latest configuration is V, A and B (a
   quorum is two), with no vote for L. But a leader that removes itself keeps leading until the removal commits
   ([`raft.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L795-L800)),
   so L is still in the `Leader` state of term 2. A and B append the entry, but their responses to L are lost, so
   it does not commit.
2. A and B, cut off from L and V, elect a leader of term 3 under the configuration without L, which commits a new
   entry. L, not hearing of it, is still in the `Leader` state of term 2.
3. `VerifyLeader` at L returns nil: L counts its own vote and V's response, two.

A read of L's FSM after step 3 misses the entry committed in step 2. `VerifyLeader` should fail here: it exists "to
prevent returning stale data from the FSM after the peer has lost leadership"
([`api.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L928-L930)).

[`verifyLeader`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L966-L975)
starts every check with `v.votes = 1`, whatever the leader's suffrage in the latest configuration, while the
[lease check](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1047-L1054)
counts the leader only if it is a voter. Likewise, a leader that removed itself leaving one voter passes the
quorum-of-one shortcut at once, and `DemoteVoter` of the leader leaves it in the same state (not in this test). This
is not covered by #740 (for #725), which skips non-voting followers: the leader is not one of them.

`TestRaft_VerifyLeader_RemovedLeader`
([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/e75738568b5ef3b06171a90900b221c8732394ab/raft_test.go#L2173-L2253))
runs these steps, dropping A's and B's responses and giving L one-second timeouts so that it stays leader while A and
B elect. On `main` (dd4346d, go1.27.3 linux/amd64) it fails:

```
--- FAIL: TestRaft_VerifyLeader_RemovedLeader (0.79s)
    raft_test.go:2250: VerifyLeader succeeded at server-e3952a23-c50e-d067-9e73-7046b095e477 in term 2 after server-38bfd71d-32b0-4986-236e-a510dab61211 was elected in term 3 and committed an entry
```

It needs the leader to be removed (or demoted) while it keeps leading: with default timeouts its lease check steps it
down about one `LeaderLeaseTimeout` after it stops hearing from a quorum, so the window grows when the other voters'
responses are delayed rather than lost, or when its lease is longer than their election timeout, as in the test.
Transferring leadership before removing the leader avoids it. Also in v1.8.0.

A possible fix, from a formally verified fork of this library: start the count at 1 only if the leader is a voter of
its latest configuration
([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L922-L928)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

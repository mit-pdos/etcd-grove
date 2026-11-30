Title: VerifyLeader succeeds at a leader that removed itself after another leader was elected

A leader that has removed itself (not yet committed) counts its own vote in `VerifyLeader`, although it is not a
voter of the configuration it now leads. With four voters L, V, A and B, L leading in term 2:

1. L removes itself: the latest configuration is V, A and B (quorum two). A and B append the entry,
   but their responses to L are lost, so the entry does not commit and L stays leader.
2. A and B are partitioned from L and V. Holding the configuration without L, they elect a leader
   in term 3, which commits a new entry.
3. `VerifyLeader` at L returns nil: L counts its own vote and V's response, two of quorum two.

A read served from L's FSM after step 3 misses the entry committed in step 2.

`VerifyLeader` should succeed only when a quorum of the voters of the leader's latest
configuration confirms it, as the commitment and the lease check count (Ongaro's dissertation,
4.2.2: such a leader "does not count itself in majorities").

[`verifyLeader`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L966-L975) starts every check with `v.votes = 1`, whatever the
leader's suffrage in the latest configuration, against a quorum of that configuration's voters
(the [lease check](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1047-L1054) counts the leader only if it is a voter). The leader steps down only once the entry removing it
[commits](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L792-L800), so until then L's vote and V's response make two, while A and B,
also two, can elect another leader. Likewise, a leader that removed itself leaving one voter
passes the quorum-of-one shortcut at once. `DemoteVoter` of the leader leaves it in the same state (not covered by the test). #740 (for #725)
skips non-voters among the followers' responses; the leader is not among them, so it does not change this.

`TestRaft_VerifyLeader_RemovedLeader` in
[`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/e75738568b5ef3b06171a90900b221c8732394ab/raft_test.go#L2173-L2253)
runs the steps above at `main` (hashicorp/raft@dd4346dbb127), go1.27.3 linux/amd64, dropping A's and
B's responses and giving L one-second timeouts so that L stays leader while A and B elect. It fails:

```
--- FAIL: TestRaft_VerifyLeader_RemovedLeader (0.79s)
    raft_test.go:2250: VerifyLeader succeeded at server-e3952a23-c50e-d067-9e73-7046b095e477 in term 2 after server-38bfd71d-32b0-4986-236e-a510dab61211 was elected in term 3 and committed an entry
FAIL
FAIL	github.com/hashicorp/raft	0.799s
```

The window is the time L keeps leading after A and B stop answering it. With the default timeouts L's lease check
steps it down after about one `LeaderLeaseTimeout` without hearing from a quorum, so A and B must elect within that
time; the window grows when their responses to L are delayed rather than lost (L still counts a late response as
contact) or when L's lease is longer than the others' election timeout, as in the test. `VerifyLeader`'s check
should not depend on the lease to cover this. Applications that read their FSM after `VerifyLeader` for
consistent reads can return stale data while an operator removes or demotes the leader, until the change commits or
the lease check steps the leader down. Transferring leadership first avoids it. Also in v1.8.0.

A possible fix, from a formally verified fork of this library: start the count at 1 only if the leader is a voter of
its latest configuration
([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L922-L928)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

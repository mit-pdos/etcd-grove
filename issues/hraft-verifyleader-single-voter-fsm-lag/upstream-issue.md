Title: `VerifyLeader` returns before the leader's FSM has applied the committed entries, so verify-then-read can return a fresh read and then a stale one

`VerifyLeader` answers once a quorum confirms the leader, without waiting for the leader's FSM to apply the entries
committed before the call, and neither its doc comment nor `Barrier`'s says so. With the order Consul's consistent
reads use (a `Barrier` when a server becomes leader, then for each read `VerifyLeader`, then a read of the FSM), a
read can miss a write that an earlier read, at another server, already returned. At `main` (dd4346d, go1.27.3
linux/amd64), with three voters:

1. Read 1 at the leader S1 passes its checks (a `Barrier` of S1's term, then `VerifyLeader` returns nil). Before it
   reads S1's FSM, it pauses.
2. S1 transfers leadership to S2, which applies a `Barrier` of its new term.
3. S2 commits a write `w`, which S2's FSM is slow to apply; S1, now a follower, applies `w`.
4. Read 1 reads S1's FSM, after S1 has lost leadership, and returns `w`.
5. Read 2 at S2 begins after read 1 returned: `VerifyLeader` returns nil and S2's term is unchanged, but S2's FSM has
   not applied `w`, so read 2 misses it.

Read 2 returns an older state than read 1, which finished before it began. This differs from the case discussed in
#603 ([comment](https://github.com/hashicorp/raft/issues/603#issuecomment-2255962428)), a read that misses a write
another leader committed during a pause: here the first read is fresh and the second, at the current leader, is
stale. Reading the FSM before `VerifyLeader` (as suggested there) avoids it, since read 1 would then read S1's FSM
before `w` and either return that state or fail its check, and so does a `Barrier` before every read, at the cost of
a log write.

[`verifyLeader`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L966-L975) responds at once when the leader's own vote is a quorum, and [`leaderLoop`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L864-L870) responds once a quorum has answered the heartbeats; neither waits for `runFSM` to apply the entries committed before the call. In step 5, S2's commit index includes `w`, and S2's `Barrier` completed before `w` was committed, so none of read 2's checks waits for `w`. The [doc comment](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L928-L930) of `VerifyLeader` promises only that the peer is still the leader. With one voter, `VerifyLeader` answers at once and the same happens.

`TestRaft_VerifyLeader_FSMLag` in [`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/8118e39b5d6ca4d13e26ce99810360192b05d3f7/raft_test.go#L2173-L2277) fails on `main`:

```
--- FAIL: TestRaft_VerifyLeader_FSMLag (0.29s)
    raft_test.go:2275: read 2 after VerifyLeader at the leader of term 3 missed w, which read 1 returned
```

Would you take either of these?
- A note in `VerifyLeader`'s doc comment that the FSM may still lag the commit index when it returns, so a read of
  the FSM after it (with a `Barrier` only at the start of the term) may miss committed entries, and in which order
  to call them for a linearizable read.
- A call for linearizable reads that waits for the FSM to apply the entries committed when it was called (step 4 of
  the read-only queries in Ongaro's dissertation, section 6.4), which could also cover the term check suggested in
  #603 ([comment](https://github.com/hashicorp/raft/issues/603#issuecomment-2256189288)). A formally verified fork of
  this library answers `VerifyLeader` through the FSM goroutine once the entries committed before it are applied
  ([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L820-L828),
  [one-voter path](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L931-L939),
  [`fsm.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/fsm.go#L228-L230)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

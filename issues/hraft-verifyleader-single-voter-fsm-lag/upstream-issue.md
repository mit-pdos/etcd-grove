Title: A read after `Barrier` and `VerifyLeader` can miss a write that another server's read already returned

At `main` (dd4346d, go1.27.3 linux/amd64), a read that checks leadership as Consul's consistent reads do (a `Barrier` once per term, then `VerifyLeader`, then a read of the FSM) can miss a write that an earlier read, at another server, returned:

1. With three voters, read 1 at the leader S1 passes its checks (a `Barrier` of S1's term, then `VerifyLeader` returns nil); it reads S1's FSM later.
2. S1 transfers leadership to S2, which applies a `Barrier` of its new term.
3. S2 commits a write `w`, which S2's FSM is slow to apply; S1, now a follower, applies `w`.
4. Read 1 reads S1's FSM and returns `w`.
5. Read 2 at S2 begins after read 1 returned: `VerifyLeader` returns nil and S2's term is unchanged, but S2's FSM has not applied `w`, so read 2 misses it.

Read 2 should return `w`. Which do you prefer? Either `VerifyLeader` answers only once the leader's FSM has applied every entry committed when it was called (step 4 of the read-only queries in Ongaro's dissertation, section 6.4), or its doc comment says that the FSM may still lag the commit index when it returns.

[`verifyLeader`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L966-L975) responds at once when the leader's own vote is a quorum, and [`leaderLoop`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L864-L870) responds once a quorum has answered the heartbeats; neither waits for `runFSM` to apply the entries committed before the call. In step 5, S2's commit index includes `w`, and S2's `Barrier` completed before `w` was committed, so none of read 2's checks waits for `w`. The [doc comment](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L928-L930) of `VerifyLeader` promises only that the peer is still the leader.

`TestRaft_VerifyLeader_FSMLag` in [`raft_test.go`](https://github.com/zeldovich/hashicorp-raft/blob/repro/hraft-verifyleader-single-voter-fsm-lag/raft_test.go#L2191-L2277) fails on `main`:

```
--- FAIL: TestRaft_VerifyLeader_FSMLag (0.29s)
    raft_test.go:2275: read 2 after VerifyLeader at the leader of term 3 missed w, which read 1 returned
```

Applications that read their FSM after `VerifyLeader` with a `Barrier` once per term, not before every read (the recipe described in #603), when a follower can apply an entry before the leader's FSM does. A `Barrier` before every read avoids it, at the cost of a log write. With one voter, `VerifyLeader` answers at once and the same happens.

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

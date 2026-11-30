Title: `VerifyLeader` returns before the leader's FSM has applied the committed entries, so verify-then-read can return a fresh read and then a stale one

`VerifyLeader` returns once a quorum confirms the leader. It does not wait for the leader's FSM to apply the entries
committed before the call, and neither its doc comment nor `Barrier`'s says so. Consul's consistent reads use this
order: a `Barrier` when a server becomes leader, then, for each read, `VerifyLeader` and a read of the FSM. With that
order, a read can miss a write that an earlier read at another server already returned. In the test, there are three
voters:

1. Read 1 starts at the leader S1. S1 has applied a `Barrier` of its term, and `VerifyLeader` returns nil. Read 1
   then pauses before it reads S1's FSM.
2. S1 transfers leadership to S2. S2 applies a `Barrier` of its new term.
3. S2 commits a write `w`. S2's FSM is slow and has not applied `w` yet. S1 is now a follower, and it applies `w`.
4. Read 1 resumes. It reads S1's FSM and returns `w`.
5. Read 2 starts at S2 after read 1 has returned. `VerifyLeader` returns nil, and S2's term has not changed. S2's FSM
   has not applied `w`, so read 2 misses `w`.

Read 2 returns an older state than read 1, although read 1 finished first. So the two reads are not linearizable.

#603 discusses a related case
([comment](https://github.com/hashicorp/raft/issues/603#issuecomment-2255962428)): a read that misses a write
committed by another leader during a pause. Here the first read is fresh, and the later read, at the current leader,
is stale. The order suggested in #603 avoids this: read the FSM first, then call `VerifyLeader`. A `Barrier` before
every read also avoids it, but it costs a log write.

`VerifyLeader` does not wait for the leader's FSM. With a quorum of one,
[`verifyLeader`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L966-L975)
responds at once. Otherwise,
[`leaderLoop`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L864-L870)
responds when a quorum has answered the heartbeats. Neither waits for `runFSM` to apply the committed entries. In step
5, S2 has committed `w`, and S2's `Barrier` finished before `w` was committed. So none of read 2's checks waits for
`w`. `VerifyLeader`'s
[doc comment](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L928-L930) only
promises that the peer is still the leader.

`TestRaft_VerifyLeader_FSMLag`
([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/8118e39b5d6ca4d13e26ce99810360192b05d3f7/raft_test.go#L2173-L2277))
runs these steps. On `main` (dd4346d, go1.27.3 linux/amd64) it fails:

```
--- FAIL: TestRaft_VerifyLeader_FSMLag (0.29s)
    raft_test.go:2275: read 2 after VerifyLeader at the leader of term 3 missed w, which read 1 returned
```

Possible fixes:

- A note in `VerifyLeader`'s doc comment. It would say that the FSM may still lag the commit index when
  `VerifyLeader` returns. It would also say which order of `Barrier`, `VerifyLeader` and the FSM read gives a
  linearizable read. With this fix alone, Consul would have to change its consistent reads
  ([`rpc.go`](https://github.com/hashicorp/consul/blob/239fd096b832/agent/consul/rpc.go#L1090-L1099)). They call
  `VerifyLeader` and then read the FSM, with a `Barrier` only when the server becomes leader
  ([`leader.go`](https://github.com/hashicorp/consul/blob/239fd096b832/agent/consul/leader.go#L164-L166)). They would
  need to read the FSM before `VerifyLeader`, so that a read only returns state from a server that was still the
  leader when it read, and check that the term did not change in between, as #603 notes. Or they would need to issue
  a `Barrier` before every read.
- A call for linearizable reads that waits until the FSM has applied the entries committed when it was called. This is
  step 4 of the read-only queries in Ongaro's dissertation, section 6.4. The call could also check the term, as
  suggested in #603 ([comment](https://github.com/hashicorp/raft/issues/603#issuecomment-2256189288)). A formally
  verified fork of this library does the waiting part: it answers `VerifyLeader` through the FSM goroutine, after the
  committed entries are applied
  ([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L820-L828),
  [one-voter path](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L931-L939),
  [`fsm.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/fsm.go#L228-L230)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

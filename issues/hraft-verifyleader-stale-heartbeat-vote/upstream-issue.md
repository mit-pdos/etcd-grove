Title: VerifyLeader counts a delayed response to a heartbeat sent before it was called, so a deposed leader confirms itself

`VerifyLeader` counts a follower's response to a heartbeat that was already in flight when `VerifyLeader` was called. A delayed response can therefore confirm a leader that the other voters have since replaced. A read of its FSM then misses a write the new leader committed. In the test, there are three voters: L, A and B.

1. L leads term 2. L sends a heartbeat to A.
2. A is in term 2 and answers `Success`. The network delays the response.
3. L is cut off from A and B.
4. A and B elect a leader of term 3, which commits an entry `w`.
5. L does not hear about term 3. It is still in the `Leader` state of term 2.
6. `VerifyLeader` is called at L. L's new heartbeats to A and B fail.
7. A's delayed response from step 2 arrives. `VerifyLeader` returns nil. L counts its own vote and that response, which makes two.

A read of L's FSM after step 7 misses `w`, although `w` was committed before `VerifyLeader` was called. `VerifyLeader` should fail or wait here. Its doc comment says it is "used to ensure this peer is still the leader" and "to prevent returning stale data from the FSM after the peer has lost leadership" ([`api.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L928-L930)). A response to a request sent before the call cannot show that.

[`verifyLeader`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L966-L989) registers the future with each follower's replication state and wakes the heartbeat goroutines. But the votes come from the next response that arrives. [`heartbeat`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L412-L437) calls `s.notifyAll(resp.Success)` on the response to the heartbeat it was already waiting for. [`updateLastAppended`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L655-L665) calls `s.notifyAll(true)` after any successful AppendEntries, whenever it was sent. `sendLatestSnapshot` does the same after a successful InstallSnapshot; that is a separate issue, filed alongside.

#666 asks that the heartbeat response's term be checked. That does not help here, because A's response carries term 2. #108 is about when the lease clock starts, not about `VerifyLeader`. #603 discusses reads concurrent with a new leader's write. Here `w` completed before `VerifyLeader` was called. #725 and #763 are about which servers are counted. This report is about when their responses were requested.

`TestRaft_VerifyLeader_StaleHeartbeat` ([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/461830200fbb08967d73a7ed93b869ab99addb14/raft_test.go#L2173-L2282)) runs these steps. A proxy transport holds back A's response, and L gets one-second timeouts so that it keeps leading while A and B elect. On `main` (dd4346d, go1.27.3 linux/amd64) it fails (output trimmed):

```
--- FAIL: TestRaft_VerifyLeader_StaleHeartbeat (0.39s)
    raft_test.go:2279: a read of the leader's FSM after VerifyLeader at server-f80da997-… in term 2 missed w, which server-83e8d74a-… committed in term 3 before VerifyLeader was called
```

The bug needs a response delayed by about the time an election and a write take, but less than the transport's timeout. The leader must also keep leading during that time. With the same timeouts on every server, the leader's lease check usually steps it down before the others elect. The window is wider when the leader's lease is longer than the others' election timeout, as in the test. A cluster of three voters suffices. v1.8.0 has it too.

A possible fix, from a formally verified fork of this library: the heartbeat goroutine takes the pending futures out of `s.notify` before it sends, answers them with that heartbeat's response, and puts them back if the call fails ([`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L426-L464)). `updateLastAppended` no longer votes ([`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L689-L690)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

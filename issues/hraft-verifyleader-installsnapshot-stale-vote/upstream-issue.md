Title: VerifyLeader succeeds at a deposed leader when a delayed InstallSnapshot response arrives

When an InstallSnapshot to a follower succeeds, the leader counts the response as that follower's vote for every pending `VerifyLeader`. This includes calls made after the snapshot was sent. So a delayed response can confirm a leader that the other voters have already replaced. In the test, there are three voters: L, A and B. L leads term 2.

1. L's AppendEntries to A are lost for a while. L commits five entries with B.
2. L takes a snapshot, which removes the entries A needs from its log.
3. L sends the snapshot to A. A installs it and answers success in term 2. The response is delayed in the network.
4. L is cut off from A and B. A and B elect a leader of term 3, which commits an entry `w`.
5. L does not hear about term 3. It is still the leader of term 2.
6. `VerifyLeader` is called at L. L's heartbeats to A and B fail.
7. A's response from step 3 reaches L. `VerifyLeader` returns nil. L counts its own vote and A's response.

A read of L's FSM after step 7 misses `w`, which was committed before the read began. `VerifyLeader` should fail here. It is "used to ensure this peer is still the leader" and "to prevent returning stale data from the FSM after the peer has lost leadership" ([`api.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L928-L930)). A response to a request sent before the call does not show that A still follows L when the call is made.

[`sendLatestSnapshot`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L368-L377) calls `s.notifyAll(true)` when the follower answers success. That votes for every future that [`verifyLeader`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L978-L986) has registered with the follower, whenever the request was sent. The heartbeat and AppendEntries paths have the same flaw. That is a separate issue, filed alongside. In this test, every heartbeat and AppendEntries to A and B fails after step 4, so only the snapshot response confirms L. The test also fails with a fix of the heartbeat path alone. #725 and #763 are about which votes `VerifyLeader` counts. This issue is about when the counted request was sent.

`TestRaft_VerifyLeader_StaleSnapshotResponse` ([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/ccb0344df16174ffcec55976773c8945faac9c06/raft_test.go#L2173-L2347)) runs these steps through a proxy between L and A. The proxy drops L's AppendEntries in step 1, holds A's snapshot response, and fails L's requests once L is cut off. The test gives L two-second timeouts so that L keeps leading while A and B elect. It releases the response only after L's heartbeat loop for A shows that `VerifyLeader` has registered with A. On `main` (dd4346d, go1.27.3 linux/amd64) it fails (output trimmed):

```
--- FAIL: TestRaft_VerifyLeader_StaleSnapshotResponse (1.17s)
    raft_test.go:2343: VerifyLeader succeeded at the leader of term 2 after server-aaa1ef23-… was elected in term 3 and committed w; a read of its FSM after VerifyLeader returned "x4", missing w
```

The bug needs a follower that is sent a snapshot, because it fell behind by more than `TrailingLogs` entries. Its response must be delayed while the other voters elect a new leader. The old leader must keep leading meanwhile. With default timeouts, the lease check steps a leader down about one `LeaderLeaseTimeout` after it loses contact with a quorum. The window is longer when the leader's lease is longer than the followers' election timeout, as in the test. Three voters suffice. v1.8.0 has it too.

A possible fix, from a formally verified fork of this library: do not vote from `sendLatestSnapshot` ([`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L383-L392)). A successful snapshot still updates `nextIndex`, `matchIndex` and the last contact. A pending `VerifyLeader` is then answered by the follower's next heartbeat, which `verifyLeader` triggers.

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

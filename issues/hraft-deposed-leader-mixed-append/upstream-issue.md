Title: A leader that steps down while it builds an AppendEntries can send a newer leader's entries, and two servers apply different commands at one index

A leader's replication goroutine reads the previous entry and the new entries of an AppendEntries separately, then sends the request in its original term. If the leader steps down between the reads and a newer leader rewrites its log, the request mixes the two logs. A follower still in the old term accepts it, and later commits stale entries. In the test there are five voters, S1 to S5.

1. S1 leads term 2. Every server stores indexes 1 and 2.
2. A partition separates {S1, S2} from {S3, S4, S5}.
3. S1 appends A1 at 3 and A2 at 4. S2 stores both.
4. S1 appends A3 at 5. Its replication goroutine for S2 reads entry 4 (A2, term 2) as the previous entry. Its read of entry 5 is slow.
5. The link between S1 and S2 is cut.
6. S3, S4 and S5 elect a leader of term 3. It commits a no-op at 3, B1 at 4 and B2 at 5.
7. It transfers leadership to another of them, in term 4. The new leader starts every follower at index 6, so its first AppendEntries to S2 names entry 5 as the previous entry.
8. S1 rejoins S3 to S5. The term-4 leader replaces S1's entries 3 to 5 with its own.
9. The link from S1 to S2 comes back in one direction only, so S2 still hears of no later term. S1's slow read returns B2 of term 3.
10. S1 sends S2 an AppendEntries of term 2: previous entry 4 of term 2, then B2 of term 3 at 5. S2 is still in term 2 and stores it.
11. S2 reaches the term-4 leader, whose AppendEntries has previous entry 5 of term 3. It matches S2's B2.
12. S2 applies A1 at 3 and A2 at 4. The other servers applied B1 at 4.

A2 was never committed by a majority. `Apply` "is called once a log entry is committed by a majority of the cluster" and must "produce the same result on all peers" ([`fsm.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/fsm.go#L17-L20)). A request's `Term` is "the current term", and its previous entry is "for integrity checking" ([`commands.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/commands.go#L30-L38)). A request of term 2 should hold only the term-2 leader's entries.

[`replicateTo`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L222-L235) builds the request with [`setupAppendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L570-L583): `Term` is `s.currentTerm`, then come separate reads of the commit index, the previous entry and the new entries. It checks `stopCh` only [after the call](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L271-L275). Nothing checks that the server still leads that term after the reads.

#695 is a divergence from another cause, and its fix #753 does not touch `replicateTo`. #84's checklist marks "Verify the current term has not changed when preparing/processing the AppendEntries message" done via #136, which went to an integration branch; `main` has no such check. The pipelined path has the same gap; that is a separate issue, filed alongside.

`TestRaft_DeposedLeaderReplication` ([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/154bcf6410f7dc7c46495b6ea40993d523ebc9cb/raft_test.go#L2263-L2441)) plays these steps over `InmemTransport`. S1's `InmemStore` wrapper holds its first read of entry 5 until released. S1's transport wrapper returns `ErrPipelineReplicationNotSupported`, so S1 replicates through `replicateTo`. On `main` (dd4346d, go1.27.3 linux/amd64) it fails:

```
--- FAIL: TestRaft_DeposedLeaderReplication (2.10s)
    raft_test.go:2436: s1 applied "B1" and s2 applied "A2" at index 4
```

It needs five voters, a partition that lets S1's request reach S2 before any newer term does, and a leader log read that is slow at that moment, as with a slow disk or a paused goroutine. Without a slow read, the window is the time between two log reads. The divergence is silent. v1.8.0 has the same code.

A possible fix, from a formally verified fork of this library: send the request only if the server still leads the replicator's term after reading its log ([`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L241-L249)). While its term is unchanged, a leader's log only grows.

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

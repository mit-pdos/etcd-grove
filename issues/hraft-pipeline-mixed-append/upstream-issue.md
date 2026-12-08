Title: A leader that steps down while it builds a pipelined AppendEntries can send a newer leader's entries, and two servers apply different commands at one index

A leader replicates to a caught-up follower through a pipeline. `pipelineSend` reads a request's previous entry and new entries separately, then queues it in its original term. If the leader steps down between the reads and a newer leader rewrites its log, the request mixes the two logs. A follower still in the old term accepts it, and later commits stale entries. In the test there are five voters, S1 to S5. S1's log store is slow to read entry 5.

1. S1 leads term 2. Every server stores the configuration at index 1 and S1's no-op at 2. S1 replicates to each follower through a pipeline.
2. A partition separates {S1, S2} from {S3, S4, S5}.
3. S1 appends A1 at 3 and A2 at 4. The pipeline sends both to S2, which stores them.
4. S1 appends A3 at 5. `pipelineSend` for S2 reads entry 4 (A2, term 2) as the previous entry and starts reading entry 5.
5. S2's messages to S1 are lost from now on. S1's messages to S2 still arrive.
6. S3, S4 and S5 elect a leader of term 3. It commits a no-op at 3, B1 at 4 and B2 at 5.
7. That leader transfers leadership to another of S3 to S5, in term 4. The new leader starts every follower at index 6, so its first AppendEntries to S2 names entry 5 as the previous entry.
8. S1 rejoins S3 to S5. The term-4 leader replaces S1's entries 3 to 5 with its own.
9. The slow read returns B2 of term 3.
10. S1 queues on the pipeline an AppendEntries of term 2, previous entry 4 of term 2, with B2 of term 3 at 5. S2 is still in term 2 and stores it.
11. The term-4 leader reaches S2. Its AppendEntries has previous entry 5 of term 3, which matches S2's B2.
12. S2 commits and applies A1 at 3 and A2 at 4. The other servers applied B1 at 4.

A2 was never committed by a majority. The FSM's `Apply` "is called once a log entry is committed by a majority of the cluster" and must "produce the same result on all peers in the cluster" ([`fsm.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/fsm.go#L17-L20)).

[`pipelineSend`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L512-L531) builds the request with [`setupAppendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L570-L583). `Term` is `s.currentTerm`, then come separate reads of the commit index, the previous entry and the new entries. [`pipelineReplicate`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L474-L483) looks at `stopCh` only after `pipelineSend` returns. Nothing checks that the server still leads `s.currentTerm` after the reads.

#695 is a divergence from another cause, and its fix #753 does not touch `pipelineSend`. #84's checklist item to verify the term while preparing an AppendEntries went to an integration branch via #136. The non-pipelined path, `replicateTo`, has the same gap; that is a separate issue, filed alongside.

`TestRaft_DeposedLeaderPipeline` ([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/5c535224e4f5f691702eaa0f5ad1d670097e7678/raft_test.go#L2264-L2427)) runs these steps over `InmemTransport`. S1's `InmemStore` wrapper holds the first read of entry 5 whose stack contains `pipelineSend` until the test releases it. `MaxAppendEntries` is 1, so no other goroutine reads entry 5 first. On `main` (dd4346d, go1.27.3 linux/amd64) it fails (output trimmed):

```
--- FAIL: TestRaft_DeposedLeaderPipeline (2.37s)
    raft_test.go:2422: two servers applied different commands at index 4: s2 applied "A2" and s3 applied "B1"
```

It needs five voters, an asymmetric partition that lets S1's request reach S2 before any newer term does, and a slow log read at that moment, as with a slow disk or a paused goroutine. Without a slow read, the window is the time between two log reads. `InmemTransport` and `NetworkTransport` both pipeline, so this is the default path to a caught-up follower. The divergence is silent. v1.8.0 has the same code.

A possible fix, from a formally verified fork of this library: queue the request only if the server still leads the replicator's term after reading its log ([`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L543-L547)). While its term is unchanged, a leader's log only grows, so every read saw one log.

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

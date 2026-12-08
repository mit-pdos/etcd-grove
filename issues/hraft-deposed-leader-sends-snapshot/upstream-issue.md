Title: A leader that has stepped down sends a newer snapshot under its old term, and a server then applies a command that was never committed

A leader's replication to a follower can be asleep in its failure backoff when the leader steps down. When it wakes up, it may send the server's newest snapshot as a request of the old term, though that snapshot holds entries committed in a later term. A follower still in the old term installs it, and a delayed AppendEntries of the old term then writes uncommitted entries below the follower's snapshot. In the test:

1. X leads term 2. Every voter of five holds X's no-op at index 2.
2. X appends c1..c4 at 3..6. Only follower F receives them.
3. X and F are cut off. Among the other three voters only heartbeats get through. L is elected in term 3 and appends its no-op and l1 at 3..4.
4. L's AppendEntries to F fail; one carrying 3..4 is delayed. After ten failures L's replication to F backs off for 2.56s.
5. L is cut off and steps down. X is elected in term 4 and commits a no-op at 7, and with it c1..c4.
6. X reaches L, which stores and applies c1..c4. X's entry 7 is lost on the way.
7. L, with `TrailingLogs` 0, takes a snapshot at 6. Its log is now empty.
8. L's replication to F wakes up and finds entry 2 gone. It sends L's snapshot to F with term 3. F holds entry 6, installs the snapshot and keeps its log.
9. The delayed AppendEntries reaches F. F replaces 3..6 with L's no-op and l1.
10. The network heals. X's entry 7 matches F's snapshot, and F stores it.
11. X transfers leadership to F. F adds a nonvoter G.
12. F sends G entries 1..4 from its log. G applies l1 at index 4, where X applied c2.

`Apply` should only see committed entries, with the same result on every server ([`fsm.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/fsm.go#L17-L20)). `replicateTo` itself means to stop once the leader has stepped down ([`replication.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L265-L275)).

The [failure backoff](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L210-L216) in `replicateTo` does not watch `stopCh`. On waking, `setupAppendEntries` returns [`ErrLogNotFound`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L222-L224), and [`sendLatestSnapshot`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L299-L330) sends the newest snapshot with `Term: s.currentTerm`, without checking that the server still leads that term. After step 9 F's log ends below its snapshot, so [`getLastEntry`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/state.go#L167-L174) reports the snapshot and no later leader repairs 3..6.

#721 is about a follower keeping entries that conflict with the snapshot it installs; here F's log agreed with the snapshot, and the conflicting entries came after it. #761 is another delayed AppendEntries after a snapshot, which rolls back the configuration. #118 added the `stopCh` check after each request, not in the backoff.

`TestRaft_DeposedLeaderSnapshot` ([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/521ed8dc7099238d99dceac760dba3dd73f63397/raft_test.go#L1893-L2138)) routes every RPC through `InmemTransport` proxies that lose messages, and delivers the delayed one itself. On `main` (dd4346d, go1.27.3 linux/amd64) it fails (output trimmed):

```
--- FAIL: TestRaft_DeposedLeaderSnapshot (6.21s)
    raft_test.go:2136: at index 4 the new server applied "l1", but the leader of term 4 applied "c2"
```

It needs repeated failures to one follower, so that the backoff outlasts the step-down, a new leader's commit and a snapshot on the old leader. It also needs the follower to stay in the old term and an old-term AppendEntries delayed past the snapshot. The test uses `MaxAppendEntries` 2 and, on L only, `TrailingLogs` 0. The schedule is long. Some of its losses depend on the message: in step 3 the links lose AppendEntries that carry entries but deliver heartbeats, as a path that drops large packets would, and in step 6 one AppendEntries is lost. Each other step is a lost or delayed message or a valid setting. The result is a server applying a command that was never committed, at an index where the others applied a committed one.

A possible fix, from a formally verified fork of this library: in `sendLatestSnapshot`, after opening the snapshot, stop unless the server still leads the replication's term ([`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L333-L339)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

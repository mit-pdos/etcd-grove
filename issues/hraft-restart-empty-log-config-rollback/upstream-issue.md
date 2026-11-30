Title: A delayed AppendEntries after InstallSnapshot rolls the follower's configuration back

A follower whose log ends below its last snapshot treats the entries of an AppendEntries that the snapshot covers as
new, stores them again and applies their configurations. In the test:

1. Leader A's log is 1: `{A}` (bootstrap), 2: A's no-op (term 2), 3: `{A, F}` (AddVoter F), 4: `{A, F, B}`
   (AddVoter B). F joined with an empty log, so A's retry after F rejected its first AppendEntries has
   `PrevLogEntry` 0 and entries 1-3; the network delays it.
2. A sends F its snapshot at index 4 (configuration `{A, F, B}`), and F installs it.
3. The delayed request arrives: F accepts it, and `GetConfiguration` returns `{A, F}`.

F should keep `{A, F, B}`: entries 1-3 are covered by its snapshot, so they are not new (Raft, Figure 2,
AppendEntries step 4).

[`appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1527-L1533)
finds the new entries by comparing with `getLastLog` (the log store's last entry), not with the last index the server
holds including its snapshot (`getLastEntry`), and passes each to
[`processConfigurationLogEntry`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1608-L1612).
[`installSnapshot`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1959-L1971)
discards the log but leaves the last log at 0, and `NewRaft` likewise takes it from the log store, so a restarted
server whose log store ends below its snapshot does the same.

`TestRaft_InstallSnapshot_DelayedAppendEntries`
([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/9b5a8fb12d1586739a46f1210807d23f5e079f0a/raft_test.go#L3102-L3164))
plays the leader by hand. On `main` (dd4346d, go1.27.3 linux/amd64) it fails (output trimmed):

```
--- FAIL: TestRaft_InstallSnapshot_DelayedAppendEntries (0.00s)
    raft_test.go:3163:
        	Error:      	Not equal:
        	            	- Servers: ([]raft.Server) (len=3) {
        	            	+ Servers: ([]raft.Server) (len=2) {
        	            	-   ID: (raft.ServerID) (len=1) "B",
```

Until its next configuration entry, F counts votes and replicates within the old configuration, which can break
safety. Suppose a voter X of F's old configuration has since been demoted (autopilot does this): A's log is
bootstrap `{A, X}`, no-op, AddVoter F, AddVoter B, DemoteVoter X, so the voters are `{A, F, B}`. After the rollback F
holds `{A, X, F}`. Cut off from A and B with X, F campaigns, and X grants: `requestVote` checks that the candidate is
a voter in X's configuration, not that X is one
([`raft.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1701-L1706)).
F leads with its vote and X's and commits writes stored only on F and X, while A and B, a majority of the voters,
keep committing on their side
([test](https://github.com/mit-pdos/etcd-grove/blob/a5e8e14b1c/issues/hraft-restart-empty-log-config-rollback/rollback_test.go),
one real server, the others played by hand).

It needs an AppendEntries delivered after a snapshot the leader sent later (a request still queued on an old
connection after the leader retried on a new one); I have seen it only in tests.

A possible fix, from a formally verified fork of this library: set the last log to the snapshot's last entry when
`installSnapshot` discards the log
([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L1985-L1990))
and in `NewRaft` when the log store ends below the restored snapshot
([`api.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/api.go#L604-L611)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

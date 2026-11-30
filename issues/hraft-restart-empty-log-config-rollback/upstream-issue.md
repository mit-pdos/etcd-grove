Title: A delayed AppendEntries after InstallSnapshot rolls the follower's configuration back

At `main` (dd4346d), with the default configuration, a follower whose log ends below its last snapshot
treats the entries of an AppendEntries that the snapshot covers as new, stores them again and applies
their configurations. In the test below:

1. Leader A's log is 1: `{A}` (bootstrap, term 1), 2: A's no-op as leader of term 2, 3: `{A, F}` (AddVoter F),
   4: `{A, F, B}` (AddVoter B). F joined with an empty log, so A's retry after F rejected its first
   AppendEntries has `PrevLogEntry` 0 and entries 1-3; the network delays this request.
2. A sends F its snapshot at index 4, with the configuration `{A, F, B}`, and F installs it.
3. The delayed request arrives. F accepts it, and its configuration (`GetConfiguration`) becomes `{A, F}`.

A follower restarted over a log store that ends below its snapshot does the same.

F should keep `{A, F, B}`. Entries 1-3 are already in F's snapshot, which replaces the log
up to index 4 (Raft paper, section 7), so they are not new entries to append (Figure 2, AppendEntries,
step 4).

[`appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1527-L1533) decides which entries are new by
comparing each index with `getLastLog`, the last entry of the log store, not with the last index the
server holds, snapshot included (`getLastEntry`, which the consistency check above it uses). It stores
every entry past `getLastLog` and passes it to
[`processConfigurationLogEntry`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1608-L1612), which makes it the latest
configuration. [`installSnapshot`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1959-L1971) compacts the log store but leaves
the last log as it was, 0 for F, and on a restart `NewRaft` takes the last log from the log store. A
delayed request with `PrevLogEntry` 0 passes the consistency check, so F appends entries 1-3 and entry
3's configuration replaces the snapshot's.

`TestRaft_InstallSnapshot_DelayedAppendEntries` in
[`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/9b5a8fb12d1586739a46f1210807d23f5e079f0a/raft_test.go#L3102-L3164) fails at `main`
(hashicorp/raft@dd4346d, go1.27.3 linux/amd64; F's address is random):

```
--- FAIL: TestRaft_InstallSnapshot_DelayedAppendEntries (0.00s)
    raft_test.go:3163:
        	Error:      	Not equal:
        	            	Diff:
        	            	--- Expected
        	            	+++ Actual
        	            	@@ -1,3 +1,3 @@
        	            	 (raft.Configuration) {
        	            	- Servers: ([]raft.Server) (len=3) {
        	            	+ Servers: ([]raft.Server) (len=2) {
        	            	   (raft.Server) {
        	            	@@ -11,7 +11,2 @@
        	            	    Address: (raft.ServerAddress) (len=36) "44e70e1a-fc78-808b-272b-2f65d8cc3a0e"
        	            	-  },
        	            	-  (raft.Server) {
        	            	-   Suffrage: (raft.ServerSuffrage) 0,
        	            	-   ID: (raft.ServerID) (len=1) "B",
        	            	-   Address: (raft.ServerAddress) (len=1) "B"
        	            	   }
```

Until its next configuration entry, F uses an older configuration than the committed one in its snapshot:
`GetConfiguration` returns it, and as a candidate or leader F counts votes and replicates only within that
configuration. That can break safety. Say the cluster has since demoted a voter X that was a voter when F joined
(autopilot does this): A's log is bootstrap `{A, X}`, no-op, AddVoter F, AddVoter B, DemoteVoter X, so the voters
are `{A, F, B}` and X is a non-voter that keeps running. After the rollback F's configuration is `{A, X, F}`. If F
and X are then cut off from A and B, F campaigns among `{A, X, F}`, and X grants its vote: `requestVote` checks
that the candidate is a voter in X's configuration (it is), not that X is one
([`raft.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1701-L1706)). F becomes
leader with its own vote and X's and commits writes stored only on F and X, while A and B, a majority of the
voters, keep committing on their side. We reproduced this with one real server and the others played by hand.

It needs the network to deliver an AppendEntries after a snapshot the leader sent later (a request still queued on
an old connection after the leader retried on a new one); I have seen it only in the test.

A possible fix, from a formally verified fork of this library: set the last log to the snapshot's last entry when
`installSnapshot` discards the log
([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L1985-L1990)),
and in `NewRaft` when the log store ends below the restored snapshot
([`api.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/api.go#L604-L611)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

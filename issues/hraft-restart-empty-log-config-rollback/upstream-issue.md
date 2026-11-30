Title: A delayed AppendEntries after InstallSnapshot rolls the follower's configuration back

At `main` (dd4346d), with the default configuration, a follower whose log ends below its last snapshot
treats the entries of an AppendEntries that the snapshot covers as new, stores them again and applies
their configurations. In the test below:

1. Leader A's log is 1: `{A}`, 2: `{A, F}`, 3: `{A, F, B}`, all in term 1. A sends entries 1-2 to F,
   whose log is empty; the network delays this request.
2. A sends F its snapshot at index 3, with the configuration `{A, F, B}`, and F installs it.
3. The delayed request arrives. F accepts it, and its configuration (`GetConfiguration`) becomes `{A, F}`.

A follower restarted over a log store that ends below its snapshot does the same.

F should keep `{A, F, B}`. Entries 1-2 are already in F's snapshot, which replaces the log
up to index 3 (Raft paper, section 7), so they are not new entries to append (Figure 2, AppendEntries,
step 4).

[`appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1527-L1533) decides which entries are new by
comparing each index with `getLastLog`, the last entry of the log store, not with the last index the
server holds, snapshot included (`getLastEntry`, which the consistency check above it uses). It stores
every entry past `getLastLog` and passes it to
[`processConfigurationLogEntry`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1608-L1612), which makes it the latest
configuration. [`installSnapshot`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1959-L1971) compacts the log store but leaves
the last log as it was, 0 for F, and on a restart `NewRaft` takes the last log from the log store. A
delayed request with `PrevLogEntry` 0 passes the consistency check, so F appends entries 1-2 and entry
2's configuration replaces the snapshot's.

`TestRaft_InstallSnapshot_DelayedAppendEntries` in
[`raft_test.go`](https://github.com/zeldovich/hashicorp-raft/blob/repro/hraft-restart-empty-log-config-rollback/raft_test.go#L3102-L3159) fails at `main`
(hashicorp/raft@dd4346d, go1.27.3 linux/amd64; F's address is random):

```
--- FAIL: TestRaft_InstallSnapshot_DelayedAppendEntries (0.00s)
    raft_test.go:3158: 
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
        	            	    Address: (raft.ServerAddress) (len=36) "c717f6f9-f10c-121c-13f4-c46e08d5e707"
        	            	-  },
        	            	-  (raft.Server) {
        	            	-   Suffrage: (raft.ServerSuffrage) 0,
        	            	-   ID: (raft.ServerID) (len=1) "B",
        	            	-   Address: (raft.ServerAddress) (len=1) "B"
        	            	   }
```

Until its next configuration entry, F uses an older configuration than the committed one in
its snapshot: `GetConfiguration` returns it, and as a candidate or leader F counts votes and replicates
only within `{A, F}`, leaving B out. It needs the network to deliver an AppendEntries after a snapshot
the leader sent later, with configuration entries the snapshot covers; I have seen it only in the test.

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

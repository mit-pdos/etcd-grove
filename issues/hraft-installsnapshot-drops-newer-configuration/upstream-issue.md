Title: InstallSnapshot sets a follower's configuration to the snapshot's even when the log it keeps holds a newer one

On `main` (dd4346d, go1.27.3 linux/amd64), with a log store that is not a `MonotonicLogStore` (`InmemStore`,
raft-boltdb), a follower that installs a snapshot and keeps its log entries after the snapshot's index takes the
snapshot's configuration as its latest configuration, even when one of the kept entries holds a newer configuration.
In the test, the follower holds the configuration `{leader, follower, other}` at index 1, a command at index 2,
and `{leader, follower, other, new}` (a voter added) at index 3; its response to them was lost. The
leader commits index 2 without the follower, takes a snapshot at index 2 (configuration `{leader, follower, other}`)
and sends it. After installing it, the follower still holds index 3, but `GetConfiguration` returns `{leader,
follower, other}` until another configuration entry or a restart.

The follower's latest configuration should be the last one in its log, `{leader, follower, other,
new}`. That is what `latest` is defined to be: "the latest configuration in the log/snapshot (may be committed or
uncommitted)" ([`configuration.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/configuration.go#L152-L153)),
and what `GetConfiguration` documents returning: "the latest configuration. This may not yet be committed."
([`api.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L943-L944)).
`NewRaft` computes it from the same snapshot and log after a restart.

After restoring the snapshot,
[`installSnapshot`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1959-L1961)
sets the latest and the committed configuration to the snapshot's, then
[compacts the log](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1963-L1971)
up to the snapshot's index, keeping the entries after it. Their configuration entries are never processed
again: [`appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1526-L1532)
skips the entries the follower already holds, and only
[`NewRaft`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L610-L622)
scans the log after the snapshot for them. #735 (the fix proposed for #721) does not change this case: it keeps the
log when the log holds the snapshot's last entry, as here, and the kept log still gets the snapshot's
configuration.

`TestRaft_InstallSnapshot_KeepsLatestConfiguration`
([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/c60d39debb481f69a09daa667145327e8621fa74/raft_test.go#L1893-L1958))
plays the leader by hand, since the in-memory transport cannot lose a response. On `main` (dd4346d) it fails
(output trimmed):

```
--- FAIL: TestRaft_InstallSnapshot_KeepsLatestConfiguration (0.00s)
    raft_test.go:1957:
        	Error:      	Not equal:
        	            	Diff:
        	            	--- Expected
        	            	+++ Actual
        	            	@@ -1,3 +1,3 @@
        	            	 (raft.Configuration) {
        	            	- Servers: ([]raft.Server) (len=4) {
        	            	+ Servers: ([]raft.Server) (len=3) {
        	            	@@ -16,7 +16,2 @@
        	            	    Address: (raft.ServerAddress) (len=5) "other"
        	            	-  },
        	            	-  (raft.Server) {
        	            	-   Suffrage: (raft.ServerSuffrage) 0,
        	            	-   ID: (raft.ServerID) (len=3) "new",
        	            	-   Address: (raft.ServerAddress) (len=3) "new"
        	            	   }
        	Test:       	TestRaft_InstallSnapshot_KeepsLatestConfiguration
```

This happens when a cluster changes its membership and a follower whose AppendEntries responses were lost is sent
a snapshot: the leader must have compacted its log past the follower's next index, so with the default
`TrailingLogs` (10240) the follower must be that many entries behind (the test uses a small log). The follower then counts votes and commitment in the older configuration: with a voter added,
as here, it can be elected by a majority of the old configuration that is not one of the new. In a longer test with
four servers, such a follower became leader on the minority side of a partition and committed a different
command at an index where the majority side's leader had already committed one.

A possible fix, from a formally verified fork of this library: when `installSnapshot` keeps the log, process the
configuration entries after the snapshot's index, as `NewRaft` does
([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L1968-L1981)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

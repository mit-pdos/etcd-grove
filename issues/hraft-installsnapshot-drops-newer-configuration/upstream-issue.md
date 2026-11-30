Title: InstallSnapshot sets a follower's configuration to the snapshot's even when the log it keeps holds a newer one

A follower that installs a snapshot and keeps its log entries after the snapshot's index takes the snapshot's
configuration as its latest, even when a kept entry holds a newer one (with a log store that is not a
`MonotonicLogStore`, such as `InmemStore` or raft-boltdb). In the test, the follower holds `{leader, follower,
other}` at index 1, a command at 2 and `{leader, follower, other, new}` at 3, but its response was lost; the leader
commits index 2 without it and sends a snapshot at index 2. After installing it, the follower still holds index 3,
but `GetConfiguration` returns `{leader, follower, other}` until the next configuration entry or a restart.

It should return `{leader, follower, other, new}`: the latest configuration is the last one in the log, committed or
not ([`configuration.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/configuration.go#L152-L153),
[`GetConfiguration`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L943-L944)),
and `NewRaft` computes exactly that from the same snapshot and log.

[`installSnapshot`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1959-L1961)
sets the configuration to the snapshot's and then only
[compacts the log](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1963-L1971);
the kept entries' configurations are never processed again
([`appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1526-L1532)
skips entries the follower holds; only
[`NewRaft`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L610-L622) rescans
them). #735 (for #721) keeps the log in this case, so it does not change this.

`TestRaft_InstallSnapshot_KeepsLatestConfiguration`
([`raft_test.go`](https://github.com/upamanyus/hashicorp-raft/blob/c60d39debb481f69a09daa667145327e8621fa74/raft_test.go#L1893-L1958))
plays the leader by hand. On `main` (dd4346d, go1.27.3 linux/amd64) it fails (output trimmed):

```
--- FAIL: TestRaft_InstallSnapshot_KeepsLatestConfiguration (0.00s)
    raft_test.go:1957:
        	Error:      	Not equal:
        	            	- Servers: ([]raft.Server) (len=4) {
        	            	+ Servers: ([]raft.Server) (len=3) {
        	            	-   ID: (raft.ServerID) (len=3) "new",
```

It needs a membership change while a follower whose AppendEntries responses were lost falls behind the leader's
compacted log (with the default `TrailingLogs`, 10240 entries behind). The follower then counts votes and
commitment in the older configuration: in a longer test with four servers, it became leader on the minority side of
a partition and committed a different command at an index where the majority's leader had already committed one.

A possible fix, from a formally verified fork of this library: when `installSnapshot` keeps the log, process the
configuration entries after the snapshot's index, as `NewRaft` does
([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L1968-L1981)).

Found while formally verifying a system built on this library. Written with the assistance of generative AI; I reproduced the bug and reviewed the report.

---
upstream: none
checked: 2026-11-30
links:
  - hashicorp/raft#721 issue open: related, not this bug: InstallSnapshot keeps divergent entries below the snapshot
  - hashicorp/raft#728 issue open: related, not this bug: configuration entries lost on restart (RestoreCommittedLogs)
  - hashicorp/raft#735 pr open: related, not this bug: #721's fix deletes a conflicting log, but a log it keeps still gets the snapshot's configuration
blocks-proof: yes
---
# raft: `InstallSnapshot` that keeps the log sets the follower's configuration to the snapshot's, though a kept entry holds a newer one, and two leaders can commit different entries at one index

A follower that installs a snapshot and keeps its log entries after the snapshot sets its latest
configuration to the snapshot's, even when a kept entry holds a newer configuration (an uncommitted
`AddVoter`). `GetConfiguration` returns the older one until the next configuration entry or a restart,
and the follower counts votes and commitment in it: with `{L, A, F}` in the snapshot and
`{L, A, F, X}` in its log, it leads with two votes of four and commits entries only `A`
acknowledges, while `L` and `X`, after one more change, commit different entries at the same indexes.

**Expected:** a server's latest configuration is "the latest configuration in the log/snapshot (may be
committed or uncommitted)" ([`configuration.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/configuration.go#L152-L153);
`GetConfiguration` "returns the latest configuration. This may not yet be committed.",
[`api.go`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L943-L944)),
after a snapshot install as after a restart (`NewRaft` rescans the entries after the snapshot).

**Impact:** a cluster changing its membership while a follower whose AppendEntries responses were lost
is sent a snapshot, with a log store that is not a `MonotonicLogStore` (`InmemStore`, raft-boltdb;
raft-wal clears the follower's log, so it is not affected). The leader must have compacted its log
past the follower's next index: with the default `TrailingLogs` (10240) the follower must be that far
behind (the test below sets `TrailingLogs` to 0). The follower's later elections and commits use the
stale configuration, and two leaders can commit different entries at one index. #735, the fix
proposed upstream for #721, keeps the log in this case and does not change it. Present in v1.8.0 and
`main`.

**Reproduction:** for upstream, `TestRaft_InstallSnapshot_KeepsLatestConfiguration` in hashicorp/raft's
own `raft_test.go` (one follower, the leader played by hand; it checks `GetConfiguration`; see
Upstream draft). Here, `TestSnapshotInstallKeepsOlderConfiguration` in
[`issues/hraft-installsnapshot-drops-newer-configuration/config_test.go`](hraft-installsnapshot-drops-newer-configuration/config_test.go)
shows the safety violation with four real servers, run by
[`issues/hraft-harness/run.sh`](hraft-harness/README.md) against hashicorp/raft@dd4346dbb127 (`main`,
2026-11-23) and v1.8.0 (`0f543c0`), go1.27.3 linux/amd64:

```
$ issues/hraft-harness/run.sh ../raft 5 hraft-installsnapshot-drops-newer-configuration
hraft-installsnapshot-drops-newer-configuration: 5 failed, 0 passed
    config_test.go:589: state-machine safety violated: at index 9 S3 applied "b" but S1 applied "c"
```

**Cause:** [`installSnapshot`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1959-L1961) sets the latest and the committed configuration
to the snapshot's and then only [compacts the log](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1963-L1971); the kept entries'
configurations are never processed again ([`appendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L1526-L1532) skips entries it
already holds, and only [`NewRaft`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L610-L622) rescans them).

**Possible fix** (the verification fork): when `installSnapshot` keeps the log, process the
configuration entries after the snapshot's index, as `NewRaft` does
([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L1968-L1981)).

## Proof

yes: the verification fork, when it keeps the log, takes the latest configuration from the entries
after the snapshot (fork `cc3148d`, `examples/dsverify/hraft/raft.go`'s `installSnapshot`; it keeps the
log only if it holds the snapshot's last entry, fork `5c0b97e`, #721).

## Upstream draft

The issue text to file: [`hraft-installsnapshot-drops-newer-configuration/upstream-issue.md`](hraft-installsnapshot-drops-newer-configuration/upstream-issue.md), first drafted by Nickolai
Zeldovich, revised 2026-11-30 after review. Its regression test, `TestRaft_InstallSnapshot_KeepsLatestConfiguration` in hashicorp/raft's own `raft_test.go`,
is on branch `repro/hraft-installsnapshot-drops-newer-configuration` of upamanyus/hashicorp-raft (`c60d39debb48`: Nickolai's commit, unchanged); `go test -run '^TestRaft_InstallSnapshot_KeepsLatestConfiguration$' .` there
fails on `main`. Not filed yet.

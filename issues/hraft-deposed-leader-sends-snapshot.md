---
upstream: none
checked: 2026-12-08
links:
  - hashicorp/raft#721 issue open: related, not this bug: divergent entries kept below a snapshot on InstallSnapshot (another route to never-committed entries on a follower)
  - hashicorp/raft#761 issue open: related, not this bug: a delayed AppendEntries after a snapshot rolls back the configuration (ours)
  - hashicorp/raft#118 pr merged: historical: the stopCh check at the top of replicateTo's loop, not in its failure backoff
blocks-proof: yes
---
# raft: a deposed leader sends a newer snapshot under its old term, and a late AppendEntries then leaves never-committed entries below a follower's applied index

A leader's replication goroutine that is asleep in its failure backoff when the leader steps down wakes
up, finds the entry it needs compacted, and sends the server's newest snapshot under its old term,
with no check that the server still leads it. That snapshot can hold entries committed only in a newer
term. A follower still in the old term installs it; a delayed AppendEntries from the old leader then
puts that leader's never-committed entries below the follower's applied index, and once the follower
leads, it replicates them: at one index, two servers apply different commands.

**Expected:** every server should apply the same command at each index (Raft's State Machine Safety,
§5.4.3); an InstallSnapshot of term T should carry only what the term-T leader's log holds.

**Impact:** six servers in the test (five voters, a nonvoter added at the end), partitions and delayed
messages, snapshots compacting the log: a long schedule, but every step is a fault a real network
makes. Divergent state machines, silently. Present in v1.8.0 and `main`.

**Reproduction:** `TestDeposedLeaderSnapshot` in
[`issues/hraft-deposed-leader-sends-snapshot/deposed_snapshot_test.go`](hraft-deposed-leader-sends-snapshot/deposed_snapshot_test.go)
(exported API only: a user `Transport` around the harness's in-process one that loses and delays chosen
AppendEntries, `MaxAppendEntries` 3), run by [`issues/hraft-harness/run.sh`](hraft-harness/README.md)
against hashicorp/raft@dd4346dbb127 (`main`, 2026-11-23) and v1.8.0 (`0f543c0`), go1.27.3 linux/amd64,
2026-12-08 (5 of 5 fail on each; 5 of 5 pass on the fork):

```
$ issues/hraft-harness/run.sh ../raft 5 hraft-deposed-leader-sends-snapshot
hraft-deposed-leader-sends-snapshot: 5 failed, 0 passed
    deposed_snapshot_test.go:687: state-machine safety violated: at index 5 S1 applied "c2" but S6 applied "l1"
```

**Cause:** [`replicateTo`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L210-L216)'s
failure backoff does not watch `stopCh`; on `ErrLogNotFound` it calls
[`sendLatestSnapshot`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L299-L330),
which opens the newest snapshot and sends it with `Term: s.currentTerm`, the term the goroutine was
started in. The AppendEntries path has the same gap
([`hraft-deposed-leader-mixed-append`](hraft-deposed-leader-mixed-append.md)); the snapshot path is
another one.

## Proof

yes: the verification fork sends the snapshot only if the server still leads the replicator's term
after opening it (fork `5894fa2`,
[`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L332-L339)).

## Fix

Not on a branch. The fork's check after `Open`: a server's term only grows, so a snapshot opened while
it still leads the term is one that term's leader holds.

## Notes

From dsverify-lab `examples/hraft/proof/issues/deposed-leader-snapshot.md` (stage 3; the test ported
unchanged but for the harness's import paths). Never checked upstream until 2026-12-08: it stayed in the
lab when hraft moved here.

## Upstream draft

The issue text to file: [`hraft-deposed-leader-sends-snapshot/upstream-issue.md`](hraft-deposed-leader-sends-snapshot/upstream-issue.md), written 2026-12-08 in the form of
the five filed on 2026-11-30 (#760-#764). Its regression test, `TestRaft_DeposedLeaderSnapshot` in hashicorp/raft's own `raft_test.go`
(upstream's test tools only), is on branch `repro/hraft-deposed-leader-sends-snapshot` of upamanyus/hashicorp-raft (`521ed8dc7099`, one commit on
`main` dd4346d); `go test -run '^TestRaft_DeposedLeaderSnapshot$' .` there fails 10 of 10 on `main` (go1.27.3 linux/amd64), and passes 10 of
10 with the fork's fix ported onto it. Not filed yet.

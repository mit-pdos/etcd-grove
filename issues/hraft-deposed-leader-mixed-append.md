---
upstream: none
checked: 2026-12-08
links:
  - hashicorp/raft#695 issue open: related, not this bug: a heartbeat on the transport's goroutine changes the term under the leader loop (state-machine safety under a concurrent step-down, another cause)
  - hashicorp/raft#753 pr open: #695's fix; does not touch how replicateTo builds its request
  - hashicorp/raft#84 issue closed: related, historical: its checklist asks to verify the term has not changed while preparing an AppendEntries
blocks-proof: yes
---
# raft: a deposed leader's replication sends an AppendEntries that mixes its old and its new log, and two servers apply different commands at one index

A leader's replication goroutine builds an AppendEntries from several separate reads of the log and
sends it under the term it was started in. If the leader steps down while it builds the request, and
as a follower replaces part of its log with a newer leader's entries, the request carries the old term
and the old previous entry but entries of the new log. A follower still in the old term accepts it;
a later leader then matches on the stray entry and the follower commits its own stale entries below it:
two servers apply different commands at the same index.

**Expected:** every server should apply the same command at each index (Raft's State Machine Safety,
§5.4.3): an AppendEntries of term T should hold only entries of the term-T leader's log.

**Impact:** five voters (the follower must stay in the old term while three others elect two leaders),
a partition that later heals, and a leader whose log read is slow at the wrong moment (a slow disk, a
paused goroutine): divergent state machines, silently. Present in v1.8.0 and `main`.

**Reproduction:** `TestDeposedLeaderMixedAppend` in
[`issues/hraft-deposed-leader-mixed-append/deposed_test.go`](hraft-deposed-leader-mixed-append/deposed_test.go)
(exported API only: 5 voters, a user `LogStore` whose one read blocks, like a slow disk), run by
[`issues/hraft-harness/run.sh`](hraft-harness/README.md) against hashicorp/raft@dd4346dbb127 (`main`,
2026-11-23) and v1.8.0 (`0f543c0`), go1.27.3 linux/amd64, 2026-12-08 (5 of 5 fail on each; 5 of 5 pass
on the fork):

```
$ go test ./hraft-deposed-leader-mixed-append/      # in run.sh's module, against main
--- FAIL: TestDeposedLeaderMixedAppend (0.75s)
    deposed_test.go:329: S2 stored, at 5, "B2" of term 3 from S1's term-2 replication goroutine (S1 is in term 3)
    deposed_test.go:360: state-machine safety: S1 applied "B1" and S2 applied "A2" at index 4
```

**Cause:** [`replicateTo`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L202-L231)
builds the request with [`setupAppendEntries`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L570-L590)
(the commit index, then `setPreviousLog`, then `setNewLogs`, each a separate read) and sends it with
`Term: s.currentTerm`; it looks at `stopCh` only after the call. Nothing checks that the server still
leads that term after reading its log.

## Proof

yes: the verification fork sends the request only if the server still leads the replicator's term after
reading its log (fork `004dfaa`,
[`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L240-L249)).

## Fix

Not on a branch. The fork's check, `if r.getState() != Leader || r.getCurrentTerm() != s.currentTerm {
return true }` just before the call: while the term is unchanged the leader's log only grows, so every
read saw a prefix of one log. The pipelined path needs the same
([`hraft-pipeline-mixed-append`](hraft-pipeline-mixed-append.md)).

## Notes

From dsverify-lab `examples/hraft/proof/issues/deposed-leader-mixed-append.md` (stage 1; the test
ported unchanged but for the harness's import paths). Never checked upstream until 2026-12-08: it stayed
in the lab when hraft moved here.

## Upstream draft

The issue text to file: [`hraft-deposed-leader-mixed-append/upstream-issue.md`](hraft-deposed-leader-mixed-append/upstream-issue.md), written 2026-12-08 in the form of
the five filed on 2026-11-30 (#760-#764). Its regression test, `TestRaft_DeposedLeaderReplication` in hashicorp/raft's own `raft_test.go`
(upstream's test tools only), is on branch `repro/hraft-deposed-leader-mixed-append` of upamanyus/hashicorp-raft (`154bcf6410f7`, one commit on
`main` dd4346d); `go test -run '^TestRaft_DeposedLeaderReplication$' .` there fails 10 of 10 on `main` (go1.27.3 linux/amd64), and passes 10 of
10 with the fork's fix ported onto it. Not filed yet.

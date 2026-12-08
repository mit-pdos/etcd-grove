---
upstream: none
checked: 2026-12-08
links:
  - hashicorp/raft#695 issue open: related, not this bug: a heartbeat on the transport's goroutine changes the term under the leader loop (another cause)
  - hashicorp/raft#753 pr open: #695's fix; does not touch pipelineSend
blocks-proof: yes
---
# raft: a deposed leader's pipelined replication sends an AppendEntries that mixes its old and its new log, and two servers apply different commands at one index

The pipelined case of [`hraft-deposed-leader-mixed-append`](hraft-deposed-leader-mixed-append.md),
a second path with the same root cause: once a follower is caught up, the leader replicates to it
through a pipeline, whose requests are built by the same separate reads of the log and queued under the
term the goroutine was started in, with no check that the server still leads it. A leader that steps
down and rewrites its log while building one sends an old-term request holding new-log entries; a
follower still in the old term stores it, and later commits its own stale entries below it.

**Expected:** every server should apply the same command at each index (Raft's State Machine Safety,
§5.4.3).

**Impact:** as for the non-pipelined path, with a transport that pipelines (upstream's
`NetworkTransport` does, so this is the path a caught-up follower is replicated on by default). Present
in v1.8.0 and `main`.

**Reproduction:** `TestPipelineMixedAppend` in
[`issues/hraft-pipeline-mixed-append/pipeline_test.go`](hraft-pipeline-mixed-append/pipeline_test.go)
(exported API only: 5 voters, a user `LogStore` whose one read blocks, like a slow disk, and a
`Transport` that only notes which goroutine opens a pipeline), run by
[`issues/hraft-harness/run.sh`](hraft-harness/README.md) against hashicorp/raft@dd4346dbb127 (`main`,
2026-11-23) and v1.8.0 (`0f543c0`), go1.27.3 linux/amd64, 2026-12-08 (5 of 5 fail on each; 5 of 5 pass
on the fork):

```
$ go test ./hraft-pipeline-mixed-append/      # in run.sh's module, against main
--- FAIL: TestPipelineMixedAppend (0.73s)
    pipeline_test.go:371: S2 stored, at 5, "B2" of term 3 from S1's term-2 pipeline (S1 is in term 4)
    pipeline_test.go:402: state-machine safety: S1 applied "B1" and S2 applied "A2" at index 4
```

**Cause:** [`pipelineSend`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L512-L524)
builds the request with `setupAppendEntries` and queues it with `p.AppendEntries`;
[`pipelineReplicate`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/replication.go#L446-L486)
looks at `stopCh` only after `pipelineSend` returns.

## Proof

yes: the verification fork queues the request only if the server still leads the replicator's term
after reading its log (fork `4dd03b4`,
[`replication.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/replication.go#L543-L547)).

## Fix

Not on a branch. The same check as in `replicateTo`, just before `p.AppendEntries`.

## Notes

From dsverify-lab `examples/hraft/proof/issues/pipeline-mixed-append.md` (stage 2; the test ported
unchanged but for the harness's import paths). Never checked upstream until 2026-12-08: it stayed in the
lab when hraft moved here.

## Upstream draft

The issue text to file: [`hraft-pipeline-mixed-append/upstream-issue.md`](hraft-pipeline-mixed-append/upstream-issue.md), written 2026-12-08 in the form of
the five filed on 2026-11-30 (#760-#764). Its regression test, `TestRaft_DeposedLeaderPipeline` in hashicorp/raft's own `raft_test.go`
(upstream's test tools only), is on branch `repro/hraft-pipeline-mixed-append` of upamanyus/hashicorp-raft (`5c535224e4f5`, one commit on
`main` dd4346d); `go test -run '^TestRaft_DeposedLeaderPipeline$' .` there fails 10 of 10 on `main` (go1.27.3 linux/amd64), and passes 10 of
10 with the fork's fix ported onto it. Not filed yet.

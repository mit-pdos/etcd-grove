---
upstream: none
checked: 2026-12-01
links:
blocks-proof: no
---
# antithesis-fm: a role read off raft's main loop may be reported out of order with a reply or a later role (potential issue, not reproduced)

A potential issue in Antithesis's tracer, `antithesis-fm/server/wrap.go` at
antithesishq/hashicorp-raft-formalized@abcc6e40. `syncRole` (174-179) reads `r.State()` outside
`roleMu`, and nothing ties that read to the reply flush. Three of its callers run off raft's main loop:
`attach` (199, with no flush), `tracedSink.Close` (370-371, flush then read, on raft's snapshot
goroutine for a snapshot the node takes itself), and `tracedLogs.DeleteRange` (305-306, flush then read,
on the snapshot goroutine when snapshot compaction calls it, as in the default Antithesis build:
`scripts/build-env.sh`, `SNAPSHOTS=1`, `TRAILING_LOGS=0`). Two orders, both allowed by Go, would give a
stream the binding rejects although raft is right:

- **A role reported before an answered TimeoutNow's reply.** The node is a candidate when a TimeoutNow
  arrives. Its `rpc.recv` is reported and the node is put in `tn`. Raft answers the request without a
  change of role, then steps down to follower on a vote or pre-vote response of a higher term. Now
  suppose the off-main caller flushes before raft's answer and reads the state after raft stored
  `Follower`, and it reports `role follower` before the observer's flush reports the reply (and before
  the delivery goroutine's next 200µs poll). The reply then makes the binding run `TimeoutNow(n)`: the
  node is a candidate with `transfer` while raft follows. The node's next term adoption as a follower is
  then read as an election with no pre-vote, and is rejected. This is the run etcd-grove confirmed
  against its own port of this tracer, where the reader was a vote-request goroutine
  (`notes/hraft-antithesis-h2-refinement.md` §12.0.S, branch `hraft-antithesis-h2b/2026-11-30`; streams
  `syncrole-before-timeoutnow-reply*.ndjson`, rejected by TLC with this repository's `RaftBinding.tla`,
  §12.5). That exact run does not exist here, because `wrap.go`'s outgoing RPC wrappers and `tracedFSM`
  report no role.
- **A stale role reported after a later one.** The off-main caller reads `Candidate`. Raft's main loop
  then stores `Follower` and its observer reports `role follower`. Only after that does the caller take
  `roleMu` and report `role candidate`, because `candidate` differs from `lastRole`. The binding then
  holds a candidate that raft is not, and the same adoption is rejected.

**Why not an issue:** found by reading, and not driven to a rejected stream. In each case the window is
between two consecutive statements of `wrap.go` with no blocking point: `Close`'s `flushReply()` and the
`r.State()` in `syncRole()`, `DeleteRange`'s the same, and `syncRole`'s `r.State()` and the
`roleMu.Lock()` in `reportRole`, which only raft's main loop and these same callers take. Raft's main
loop has to do its answer and its role store (about a microsecond), or its store, observer flush and
role report, inside that window. So the caller's goroutine would have to be preempted at that exact
point, while the preconditions above hold. A test that changes only the scheduling from outside
(channels, the network, observers, the FSM) cannot reach that point. Reproducing it would take a pause
hook added inside `wrap.go`, which was not done. `attach` would need the goroutine that built raft to
stall between `t.raft.Store(r)` (198) and the read (199) while raft became a candidate and handled a
request. Before `Store`, the delivery goroutine waits (`await`) and the first heartbeat timeout is 2s
away. Nothing here confirms the issue. If it is real, it is far rarer than
[`antithesis-hraft-timeoutnow-recv-before-handoff`](../issues/antithesis-hraft-timeoutnow-recv-before-handoff.md).

## Proof

no: Antithesis's tracer, outside etcd-grove's results. etcd-grove's port carried the reachable form
(a role read by a vote-request goroutine) and fixed it there (§12.7: `syncRole` reads the role, flushes
the reply and reports the role, all under `roleMu`).

## Notes

The fix, if it is wanted anyway: read the role, flush the reply and report the role under one lock
(`roleMu.Lock(); role := …r.State()…; t.flushReply(); if role != t.lastRole {…}; roleMu.Unlock()`, lock
order `roleMu` then `replyMu`). A flush followed by a read is not enough off the main loop, because the
main loop can answer and store a new role between the two (§12.0.S). Found during etcd-grove's
verification of its port of the harness (#68).

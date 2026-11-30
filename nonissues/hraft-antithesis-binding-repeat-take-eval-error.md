---
upstream: none
checked: 2026-11-29
links: []
blocks-proof: no
---

# Antithesis's hashicorp raft binding: a repeated `snap.store take` with nothing pending stops TLC with an evaluation error

A defect of the vendored TLA+ trace binding (`third_party/hashicorp-raft-formalized/spec/RaftBinding.tla`,
antithesishq/hashicorp-raft-formalized at `abcc6e4`), not of hashicorp raft nor of our code. A
`snap.store` report with `kind = "take"` at an index `k <= Len(snap[n])` is "no step" (B 540-543:
`UNCHANGED <<vars, undo>>`, a repeat take at the same FSM state, or one finished after a newer
install). But `Track` still computes `CommitRec(n, ev)` for it (B 662-667): when the report's `commit`
is above the model's `commitIndex[n]` and `ApplyFollows(n, ev.commit)` holds (B 444: `c >
commitIndex[n] /\ ~LedCommit(n, c)`), it reads `pending[n][1].term` with `pending[n] = <<>>`, and TLC
stops with an evaluation error instead of a verdict.

The stream: a node commits index 2 and takes a snapshot at 2, restarts from that snapshot (the model's
`commitIndex` is 0 after `Restart`), and reports a take at 2 again with commit 2. Targeted stream
`repeat-take-after-restart` of the checker's differential tests
(`examples/dsverify/hraft/examples/antithesis/check/testdata/gen-targeted.py`; TLC's verdict in
`testdata/verdicts-targeted.txt`: ERROR at event 36).

**Why not an issue:** it is in the model, not in verified or upstream Go code, and the real raft does not
produce the stream: after a restart from a snapshot, `lastApplied` is the snapshot's index, so a take with
nothing new to snapshot is refused (`ErrNothingNewToSnapshot`) and no `snap.store` is reported. None of
H0's 200 harness streams contains it. Whether to report it to Antithesis is the project lead's call.

## Proof

no: the Go checker (`examples/dsverify/hraft/examples/antithesis/check`) reproduces TLC's behaviour (it
panics with an `EvalError` there, in `CommitRecOf`, as the differential test checks), and so must its Lean
transcription (#68 H1), so `check.Run`'s spec is silent on such a stream (its premise is that the Lean run
returns a verdict). The harness's theorem with snapshots (H4) has to show that its streams never reach it.

## Notes

Found in #68 H0 (2026-11-29, `notes/hraft-antithesis-plan.md`, "A finding in their binding").

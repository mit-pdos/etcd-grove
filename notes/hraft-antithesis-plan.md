# hashicorp raft against Antithesis's TLA+ model (#68): plan

The design is the note posted on mit-pdos/etcd-grove#68 (2026-11-29; a copy at `/shared/tmp/i68/design.md`),
approved by coordinator-E for H0 (Go only); the fork patches it proposes are held for Upamanyu's answer to
question 3. This note keeps its staging, its decisions and the open questions, and what each stage found.

The artifact: `antithesishq/hashicorp-raft-formalized` at `abcc6e4`, directory `antithesis-fm/`; its TLA+
(model `HashicorpRaft.tla`, M; binding `RaftBinding.tla`, B; configurations; `TraceKit.tla`) is vendored in
`third_party/hashicorp-raft-formalized/` (README: provenance, sha256s). Our hashicorp raft is the in-tree
fork `examples/dsverify/hraft` (project `dsv-hraft`; `notes/dsv-hraft.md`), v1.8.0 plus the lab's and R0's
fixes, with the kit `examples/hraftnet` and the theorems `hraft_nocrash_robust`, `hraft_robust`.

## R1-R5 (Antithesis's five fixes) against the fork: no claim weakener

R1 (deposed replicator), R2 (vote write order), R5 (follower commit) and R4's safety parts (c, d, e) are
fixed in the fork and proved; R3 (a stopping node applies) is on `Shutdown`'s path, which no program of
ours calls (the proof treats `shutdownCh` as never closed); R4 (a, b, g) is liveness only, R4 (f) benign
(the snapshot stores keep the newer snapshot). Two deviations of the fork from the patched model, neither a
weakener: the follower commit index can move back (`notes/dsv-hraft.md`, "The follower commit index can
move back", with its test) and R4 (f)'s in-memory `lastSnapshot` regression.

## Decisions

- **Write granularity:** one store call is one atomic durable write (`disk`), exactly M's step and BoltDB's
  assumption; a torn `StoreLogs` is outside M (question 5).
- **Architecture (Option B):** `hraft_robust`'s distributed deployment plus a **collector machine** that runs
  the Go checker live; every report is acked before raft proceeds (retried, deduplicated, accepted in per-node
  sequence); a durable generation counter per server, the collector dropping reports of a generation older
  than the node's latest `boot`. Not one process (Option A): an in-process kill leaves hashicorp raft's
  goroutines running with their share of the ghost state (question 2).
- **Harness requirements, outside M (not our choice):** every server bootstrapped, bootstrap writes
  unreported (the first `boot` reports the bootstrapped state); no membership change; `RestoreCommittedLogs`
  off; heartbeats through the consumer (no fast path); one RPC in flight per node; snapshot take vs install
  marked by the FSM snapshot's `Persist`, not by goroutine ids.
- **Checker:** a deterministic Go transcription of M + B with TLC's semantics (etcd's method,
  `notes/antithesis-check-design.md`), standard library only, in
  `examples/dsverify/hraft/examples/antithesis/check`; differential test against TLC
  (`streamcheck.py`) on their recorded traces, their mutants, perturbations and our harness's streams.
- **Reuse:** `TraceKit.tla` is byte-identical to etcd's vendored copy (vendored again, so each
  `third_party` tree is a subtree of its source); the stream reader and the checker loop are copied from
  etcd's `check` (factoring them with #67 is left for H1).

## Stages

| Stage | Scope | Interim theorem |
|---|---|---|
| H0 | Go only: vendoring, the checker, the harness, the differential tests (fork patches held) | none |
| H1 | the checker's proof (`check.Run.spec` against the Lean transcription); the Goose translation of `antithesis/` | none |
| H2 | no crashes, no snapshots taken | `hraft_antithesis_robust_nocrash` |
| H3 | + crashes and restarts over `disk` | `hraft_antithesis_robust_durable` |
| H4 | + snapshots (the model's full scope) | `hraft_antithesis_robust` |
| H5 (optional) | + graceful `Shutdown` (R3's path) | the plain name moves here if the lead counts it |

Each new top-level statement goes to Upamanyu as a packet (Today / With this change / why / risk) before it
lands.

## Open questions for the lead (all pending)

1. Graceful shutdown out of the plain name, as our choice (H5 only on request). **Pending.**
2. Option B (collector machine) over Option A (one process). **Pending.**
3. Fork patches for the harness: the monotone commit index, R4 (f)'s `advanceLastSnapshot`, R4 (a, b, g)'s
   snapshot-aware lookups; R3 only with H5. **Pending** (H0 runs on the fork without them).
4. Keep porcupine in the antithesis program (the plain theorem also implies linearizability). **Pending.**
5. Torn `StoreLogs` out (outside M and BoltDB). **Pending.**

## H0 (2026-11-29)

(Filled in below as H0 lands.)

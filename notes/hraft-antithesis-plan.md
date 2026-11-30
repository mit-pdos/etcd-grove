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
3. Fork patches for the harness. **Decided 2026-11-30 (Upamanyu):** apply all five of Antithesis's patches
   R1-R5 in their form (R5 "only forward"), so the raft we verify is the raft they tested (H2b).
4. Keep porcupine in the antithesis program (the plain theorem also implies linearizability). **Pending.**
5. Torn `StoreLogs` out (outside M and BoltDB). **Decided 2026-11-30 (Upamanyu): out**, as Antithesis's
   model's assumption (one store call, one atomic durable write); recorded in H2's docstring. The principle
   for all of #68: we assume what Antithesis assumes, and the plain-named theorem covers what they cover
   (so the pipeline, which their harness wraps, is in by H4).

## H0 (2026-11-29)

Go only, on the fork **without** the held patches; no Goose translation yet (deferred to H1: the packages
are not in `etc/dsv/hraft.py`'s list, so `etc/goose.py --check` is unchanged).

- **Vendored** `third_party/hashicorp-raft-formalized/` (README: sha256 of every file and of their 7
  recorded streams).
- **Checker** `examples/dsverify/hraft/examples/antithesis/check/` (Go transcription of M + B with TLC's
  semantics; `ndjson/`, `cmd/hcheck`; etcd's Goose subset outside `verdict.go`, `cmd/`). Differential test
  `diff_test.go` (no Java; fixtures in `check/testdata/`, README there): **556 of 556 agree with TLC** (7
  recorded traces all ACCEPTED with their notes; their 31 `mutate.py` cases; 500 perturbations; 18
  targeted streams), on kind, event, violated names, distinct-state count and notes. B is
  deterministic (maximum outdegree 1 on every fixture). Self-mutation: 41 of 58 guard flips killed; of
  the 17 survivors 10 argued equivalent, 7 on snapshot-install paths no faulty stream reaches (targeted
  install streams: follow-up for H1).
- **A finding in their binding** (not ours, not raft's): a repeated `snap.store take` (no step, B 540-543)
  with a moved commit and nothing pending makes `CommitRec` read `pending[n][1]` of `<<>>` (B 666); TLC
  stops with an evaluation error (targeted stream `repeat-take-after-restart`). Whether real raft can
  produce it is unchecked; none of our 200 streams does.
- **Harness** `antithesis/{tracer,collector,machine}/`, `server.go`, `orch.go`, `deployment.go`, runner
  `examples/dsverify/hraftantithesis/` (`ANT_RUN=1`): the design's Option B as processes in network
  namespaces (`examples/lib/robust`), crash-kill only, network faults from the start, collector outside
  the faults. Reported node names `raftN` for kit server N (the cfgs' `Server` sets). Differences from the
  design: (i) the store wrappers cannot "never block" before `attach`: `NewRaft` writes (`CurrentTerm`
  written back, a recovery `DeleteRange`) and starts goroutines before the observer is registered, so
  before attach only those two writes pass and every other write waits; (ii) timings are slower than
  the kit's (300 ms heartbeat/election, 50 ms commit timeout) to keep streams within TLC's reach;
  (iii) the configure handshake is gone (n0 = n fixed); (iv) heartbeats reach the consumer by the kit's
  transport already when no handler is set, so the wrapper's `SetHeartbeatHandler` does nothing.
- **Runs:** 160 runs with the stub checker (3/5 servers, pre-vote on/off, 40 per cfg; 5,275 kills, 976
  partitions, 467 link faults; 2.29M events): 159 passed porcupine, 1 hit its deadline (a liveness stall
  after 828 kills; still committing). Then 40 runs with the Go checker live in the collector (874 kills,
  164 partitions, 81 link faults, 646k events, 14k snapshot stores of which 546 installs): all passed.
  **TLC accepts all 200 streams**, and on the 160 Go's `hcheck` printed the identical verdict line
  (`check/testdata/verdicts-harness.txt`). So no false rejection of our raft by B, including the
  commit-index regression and R4 (f), which the binding tolerates.
- **Not done in H0:** the negative controls per fix (the harness over the fork with a fix reverted,
  design §5.2 item 5) and the Lean-side diff (H1); the generation filter never fired in a run (0 stale, 0
  duplicate reports: a killed process's unacked report never arrives), so it is covered only by
  `collector_test.go`.

## H1 (2026-11-29)

The Go checker is proved against a Lean transcription of M + B, as etcd's (`notes/antithesis-check-design.md`
§10); no top-level theorem (H2's), as etcd's S3b had none.

- **Translation:** `examples/antithesis/check` added to project `dsv-hraft` (`etc/dsv/hraft.py`'s `packages`
  and `PKGS`), into `Dsverify/`; not `verdict.go` (`!goose`), `ndjson/`, `cmd/`. Package fact `True`
  (`check/Base.lean`; `Init.lean` generated).
- **The stream reader is not translated** (as etcd's): `check/ndjson` uses `encoding/json`, `math/big`,
  `fmt`, maps and `bufio`, outside Goose's subset. Unlike etcd's harness, which builds events in memory,
  H0's collector parses each report line with `ndjson.Parse` before `Checker.Next`, so H2 must either
  hand the checker structured events (the tracer's net/rpc report carrying a `check.Event`, gob-encoded
  by the RPC layer's model), or write a Goose-subset parser with its own proof, or take the reader at the
  trust boundary. Open question for the lead (H2).
- **Lean transcription** `Dsverify/Proof/github_com/hashicorp/raft/examples/antithesis/check/Tla/`
  (`Types`, `Raft`, `Binding`, `Check`; namespace `Perennial.EtcdGrove.HraftCheck`; 2.2k lines): the Go
  definition by definition (lower camel case), `EvalM := Except String` where the Go panics (an
  `EvalError` or a `NondetError`), a report as the Go's `Event` with its `has`/`bad` bit sets. `track`,
  `replied` and `step` are split into named parts (`trackOut`, `trackViol`, `repliedDone`, ...) so that
  their proofs and budget laws stay small. **Lean vs TLC:** `check/cmd/leanexport`,
  `check/testdata/LeanDiff.lean`, `lean-diff.sh`: 560 of 560 fixtures agree (verdict kind, event,
  names). One fix found by the Hoare proof (before the final diff run): for a reply or boot report from a
  name outside `Server`, the Go's `setPending(.., -1, nil)` keeps `s.pending`; the first Lean kept
  `ns.pending`.
- **`Run.spec`** (`Dsverify/Spec/.../check/Run.lean`): for `configRO cp cfg`, `eventsRO sl evs`,
  `Config.Bounded cfg`, `Stream.Bounded evs` (every number of the stream within `±2^61`, `1 + Σ (size + 2)`
  below `2^61`) and `run cfg evs = .ok v`, `check.Run cp sl` returns `r` with `verdictRO r v`: the Lean's
  verdict (`ACCEPTED n`, `REJECTED k`, `VIOLATED k names`), no panic. Where the Lean errs (TLC's evaluation
  error) the spec is silent, as etcd's. 195 specs in all, one per Go function (`ActionSpec` for
  `s.X(n, ev)`, `NodeActionSpec`/`NodeStepSpec` for raft.go's `s.X(k)`); representation and budget in
  `Rep.lean`, `StateLaws.lean`, `EvalLaws.lean`, `SpecVocab.lean`, `Within/` (`State.Within b`,
  `StepWithin`, `GCWithin`, ...).
- **Proved and linked:** all 195 (`Link.lean`, `etc/gen-link.py --hraft-check`, list
  `etc/link-lean-first-hraft-check.txt`); no `sorry`, no axiom; collection
  `etc/tcb-collections/hraft-antithesis-check.txt`. Spec changes the proofs forced, before any was linked:
  `Remember`, `LateCommit`, `commitMove`, `SeeCommit`, `Replied`, `Track` take `ns.cfg = s.cfg` (the post's
  `State.Wf`); `IsQuorum` takes a length below `2^62`; `SnapReq` returns its fresh `*Req` owned
  (`reqPtrOwn`); `Matching` needs only `min |a| |b| < 2^63 - 1`.
- **Targeted streams** for H0's 7 snapshot-install survivors: 4 new streams kill 4 (45 of 58 mutants
  killed); the other 3 argued equivalent (`check/testdata/README.md`). The binding's repeated-take finding
  is `nonissues/hraft-antithesis-binding-repeat-take-eval-error.md`.

## H2 (2026-11-30, in progress)

The no-crash, no-snapshot theorem `hraft_antithesis_robust_nocrash` (statement: `Dsverify/Spec/.../
examples/antithesis/TopLevelRobustness.lean`, its header the packet; sent for the lead's approval
2026-11-30, pending).

- **Typed events (decided for H2):** the tracer builds `check.Event`s (`tracer/events.go`, one builder per
  report kind, W's fields) and sends them in the report (`tracer.Report{Node, Gen, Seq, Ev}`, over the
  net/rpc model with the codec generated from `examples/antithesis/rpc.toml`); the collector
  (`collector/collector.go`) runs `Checker.Next` on each report it takes and panics on a verdict. The text
  form is the runner's only (`collector/dump.go`, `!goose`: W's ndjson line, commands' values in hex, and
  the driver's Steps verifier). `tracer/events_test.go`: `ndjson.Parse(Marshal(ev))` is `ev` for every
  builder, so the live check and TLC on the dump read the same reports.
- **The checker's bounds are the program's:** the collector refuses (and stops the stream at) a report
  past `Stream.Bounded` (a number of magnitude `2^61`, the weight reaching `2^61`), so `Run.spec`'s
  premise needs no step-bound argument.
- **Scope, as constants the program enforces** (etcd's B1 pattern): `tracer.ScopeSnapshots = false` (the
  snapshot store `NoSnapshots` makes none; the transport neither sends nor accepts a snapshot request;
  threshold `2^62`; no `Snapshot` admin) and `tracer.ScopePipeline = false` (no pipeline: raft's fallback
  to one call per AppendEntries; our choice, flagged to the lead, to be restored by H4). Every server
  bootstrapped (no n0 handshake), `MinServers = 3` (M's scope), in-memory stores, timers 300/50 ms.
- **The Go:** `server.go` (`Server`, in-memory), `orch.go` (`Orch`/`OrchRun`, `Client`), `collect.go`
  (`Collector`/`Collect`), `deployment.go` (`WellFormed`); H0's disk server is `serverr.go`'s `ServerR`
  (`!goose`, the runner's crash runs, H3's starting point; no snapshots now either). The kit's helpers
  the program reuses are exported in `hraftnet/share.go` (named to sort last: the kit's import order,
  and so its package tables and proofs, are unchanged). Translated into `Dsverify/` (`antithesis`,
  `antithesis/tracer`, `antithesis/collector`); package facts `True` (no package variables: errors are
  made by functions).
- **Runs** (`examples/dsverify/hraftantithesis`, `ANT_VERIFIED=1`: the verified `Server`, no kills;
  network faults on): 40 runs (3/5 servers, pre-vote on/off, 400 operations per client), 861k events,
  the live Go checker accepted every report, porcupine passed, and **TLC accepted all 40 streams**.
  After the role races' fix (C1/C2, `notes/hraft-antithesis-h2-refinement.md` §0; the program as it now
  stands): 60 runs, 1,222,076 events, every run passed (live checker and porcupine), **TLC accepted all
  60** (streams on the VM, `/opt/i68h2-streams`).
- **The refinement** (`notes/hraft-antithesis-h2-refinement.md`, `Sim/Defs.lean`): stability holds;
  the missing facts are raft-side, hooks R1-R6 (approved by the coordinator as proof-internal, on the
  condition that no theorem's statement text changes), a separate helper round.
- **Proved (2026-11-30, linked: `antithesis/Link.lean`, `etc/gen-link.py --hraft-ant`; collection
  `etc/tcb-collections/hraft-antithesis.txt`, 0 axioms, 0 sorries):** the tracer's event builders and
  `NoSnapshots` (with `noSnapshots_isSnapStore`, over R8), the collector (`New`, `fits`, `Report` over the
  abstract report protocol `collector/Proto.lean`: laws Accept/Dup/Stale, which the refinement will
  prove), `WellFormed`/`CheckConfig`/`raftConfig`, the kit's exported wrappers, the deployment's codec
  (generated, `hraft-codec.py`) and `Register`. Raft-side R7 (pre-vote off) and R8 (`Create` may fail).
- **Left (the next round):** raft's hooks R1-R6 (refinement note §5), then the refinement's laws
  (`Sim/Defs.lean`), the tracer's wrappers (stores, FSM, transport, observer, `Sink`, `RPCSender`), the
  machine programs (`Server`, `Collector`/`Collect`, `Orch`/`OrchRun`, `admin`, `Client`) and
  `TopLevelRobustness` (`theorem hraft_antithesis_robust_nocrash`).

## H2b (2026-11-30, in progress)

- **Antithesis's patches R1-R5 in the fork** (the lead's Q3 decision; helper rc, commits f680e1169a..039564ea6e,
  one per patch; our hooks are "hook R1-R6", a separate numbering): R1 theirs (adds the `state == Leader`
  check to our term-only ones); R2 ours is line-for-line theirs (kept, their comment added); R3 as is;
  R4 (a, b, f, g) as is, (e) aligned (`sendLatestSnapshot` checks the state), (c) and (d) ours kept,
  argued the same in the commit (c: pending the lead: theirs drops our configuration scan cc3148d and adds
  `setLastLog(0,0)`); R5 theirs ("only forward"), replacing 39e0c82, so `TestI68CommitIndexRegresses`
  passes (untagged). Evidence: their R5 reproducer ported (passes), the fork's `go test ./...`, and H0's
  crash harness over the patched fork: 40 runs (kills and restarts, network faults), 409,748 events, all
  passed, **TLC accepted 40/40** (`/opt/i68p-streams` on the VM). In-tree only (not staged on
  dsverify-lab, the lead's interim decision).

## H4: required work deferred from H2b (the coordinator's decision, 2026-11-30)

H2b proves the binding's `lci < c` fact at a follower's reply (sd's finding 2) under the `noSnap` hook (route
B: the snapshot store's latest index stays 0; the kits set it false, H2's `NoSnapshots` true). When H4 restores
snapshots, `noSnap` must be removed or set false everywhere, and the general route A done first
(`notes/hraft-antithesis-h2-refinement.md` §8 "Helper rn", "Helper rr"; `/shared/tmp/i68h2/rr/SHARED.md`):
- **gap 1**: after a snapshot is sent, `nextIndex := meta.Index + 1` is safe only if `lastIndex ≤ |llog T|`; the
  replicators read `lastIndex` with no facts (the cell can hold a pre-election value): a shared invariant
  between the leader's goroutines (~0.5-0.9k lines);
- **the compaction frontier**: the log store's first index tied to the `lastSnapshotIndex` cell across install,
  compaction and restore (a ghost counter for the snapshot cell; ~0.6-0.8k lines).
These are gaps of the internal proof of `lci < c` only; no existing theorem rests on them.

~~Also deferred to H4, by the same decision: the **boot-view fact** that closes `LeadAcc`'s window between the
tracer's `RegisterObserver` and its first sync (helper lc).~~ **No longer needed** (helper lcd, 2026-11-30): the window
is closed by raft's `ran` hook, not by the first boot. The deployment's `ran i T` means "the role protocol had synced
(the observer registered, `obsRegW`) before the election write of `T`" (minted at that write's withdrawal); a leader's
crash state keeps it (`ldrFacts`), so a leader report, by the observer or by a sync, finds the role protocol synced and
the role reported `candidate` (`notes/hraft-antithesis-h2-refinement.md` §8 "Helper lcd"). Nothing rests on the
bootstrap state, so a crash line's restart needs nothing new here.

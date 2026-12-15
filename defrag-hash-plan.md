# Plan: defragmentation and hash checks (draft, 2026-12-15)

Status: DRAFT by etcd-grove-03 for Frans. Not posted, not approved. Revision references are to
`lean` `1f9b34a939e` and the etcd fork's pin `8b012706e` (`etc/goose.py`).

## Goal

Extend `etcd_robust` / theorem A, with members crashing, so that the workload also:

- defragments members while the other workloads run. Every existing check (linearizability,
  durability across crashes, compaction, leases, watches) must still pass.
- compares `HashKV` across members at the same revision, and panics if two members disagree.
- runs with etcd's corruption checks on (initial, periodic, compact-hash), and panics if a
  `CORRUPT` alarm is ever raised.

So the result covers two things. **Defragmentation never changes the data, even across a
crash.** **Replicas agree byte for byte on their key-value hashes, so etcd's corruption detector
never raises a false alarm.** Both properties are checked in Go by the workload, as in every
other example ("Top-level results and trust").

## Why this target

- **The code is new upstream code, default on, and concurrent.** The fork's pin contains etcd's
  non-blocking defragmentation (`d6af8028d9`, "Support non-blocking defragmentation", Benjamin
  Wang, 2026-09-14). It is a Beta feature gate, `NonBlockingDefrag`, that defaults to **true**. The
  bulk of the copy runs against a read snapshot while writes continue. A stop-the-world catch-up
  then appends the keys added since the snapshot. Its correctness rests on an argument that is
  easy to get wrong: keys in a "safe-range" bucket are only ever appended above all existing keys,
  and deletes are excluded by `safeRangeDeleteMu`. That lock was added because deletes made
  during the bulk phase were invisible to the catch-up.
- **Defragmentation renames a new file over the live database** (`finishDefrag`). A crash around
  the rename is exactly what the crash statement covers.
- **What corruption detection is worth depends on the absence of false alarms.** A `CORRUPT` alarm
  puts the cluster in read-only mode. Today SpecPlan's `newCorruptionChecker` says the checks'
  only effect is an alarm "which needs no guarantee". `HashByRev`'s contract claims only that it
  returns. This plan replaces both with real guarantees.
- **Most of the foundation is already verified.** bbolt is in etcd_safe with its bodies. mvcc is
  about 91% verified. The auth wrappers `authMaintenanceServer.{Defragment, Hash, HashKV, Alarm,
  Status}` are proved. Their inner `maintenanceServer` methods are names-only.

Size, counted from the Go source and rounded: about 650 unverified lines in `storage/backend`
(defrag, `Hash`), about 450 in `etcdserver/corrupt.go`, about 150 in `storage/mvcc/hash.go`,
and about 120 in `v3rpc/maintenance.go`.

## Phase 0: Go first (no Lean). Find bugs before proving anything.

1. **Extend the workload** in `examples/etcd/dist/client`. A new `RunMaint`:
   - loops over `Defragment` on a random member and `HashKV(rev)` on every member at a revision
     all of them have applied;
   - panics on a mismatch where all members answer without error (`ErrCompacted` and unavailable
     members are skipped);
   - finishes with `AlarmList`, and panics if it holds a `CORRUPT` alarm.
2. **Change the server configuration** (`examples/etcd/dist/server/server.go`, `serverConfig`):
   - set `CorruptCheckTime` and `CompactHashCheckTime` to short intervals;
   - turn on the feature gates `InitialCorruptCheck` and `CompactHashCheck`;
   - keep `NonBlockingDefrag` at its default (true);
   - let the deployment choose blocking or non-blocking defragmentation per member, so both
     paths are covered. `WellFormed` accepts both.
3. **Run it under the robust harness** (`examples/lib/robust`) with member crashes, over many
   seeds. Add a targeted test that crashes a member during defragmentation: during the bulk
   copy, the catch-up, just before and just after the rename, and before the directory sync.
4. **Check that a restart accepts what a defragmentation crash leaves behind**, a temporary
   database file in the data directory. Check this against the crash premise's first-start and
   restart leftovers (B4, `memberDisk`).
5. Record any finding in `issues/` or `nonissues/` (CLAUDE.md, "Issues in the verified code").
   A fix in the fork needs a failing test first.

**Exit:** the non-vacuity test (the real programs, concrete deployments, defragmentation and hash
checks actually exercised, alarms checked) passes. Phase 0's findings are written up.

## Phase 1: the statement change (approval needed)

The workload and the configuration are trusted text of `etcd_robust` (the programs and
`machines`), so this is a change to Frans's statement. One approval suffices, Frans's or
Upamanyu's, with an FYI to the other.

The diff to approve:

- the new workload, and its place in `Workload`;
- the configuration fields;
- the deployment's defragmentation-mode field.

`k8s_robust` is unchanged unless its member configuration is shared, and if it is, it carries the
same diff. The theorem's form does not change: it is still `Robust` over the same machines.

"The driver stays fixed": this change adds coverage of an API the driver did not exercise, which
is the case the rule allows. It is not made to ease a proof.

## Phase 2: specs (spec-first; converge to SpecPlan, strengthen it)

Start from SpecPlan's specs:

- `backend__Defrag`
- `hashStorage__{Hash, HashByRev, Hashes, Store}`
- `kvHasher__{Hash, WriteKeyValue}`
- `maintenanceServer__{HashKV, Defragment}`
- `newCorruptionChecker`
- `EtcdServer__monitorCompactHash`

The changes go in the ledger first (`notes/specs-only/ledger.md`).

1. **The hash is a function of the image.** `unsafeHashByRev` and `kvHasher` return
   `hashOf(compactRev, rev, keep, image)`, a pure function of the mvcc image restricted to
   `(compactRev, rev]`. The trust added is one claim about `hash/crc32` (names-only today): it
   computes a deterministic pure function of its input. Its value is never needed. This is a
   **trusted CSL spec** and needs Upamanyu's or E's approval.
2. **Stored hashes are true.** `hashStorage`'s invariant: every stored `KeyValueHash` is
   `hashOf` of the image at its revision. `HashByRev` returns either a stored hash or a fresh
   one.
3. **Defragmentation preserves the image.** `backend.Defrag`, in both modes: every image is
   unchanged. It runs concurrently with batch commits and readers (non-blocking mode). After a
   crash, the old file or the new one is found, and both hold the last commit's image. The memory
   and crash parts are SpecPlan's text. Its one recorded gap, a rename in OsFs, is closed by the
   Linux file extension (`fsExt` models rename).
4. **Members agree.** The cluster-level law: two members' images at the same applied revision are
   equal. It should follow from etcd_safe's invariant relating a member's mvcc state to the
   replicated log at its applied index (to be confirmed in phase 2: whether that invariant states
   the image, or only what reads return). So `hashOf` agrees across members. This is the one place the plan leans on
   the proof of etcd_safe rather than adding beside it.
5. **The checker raises no false alarm.** `PeriodicCheck`, `CompactHashCheck`, `InitialCheck`,
   `checkPeerHashes` and `getPeerHashKVs` (over the peer HTTP route `hashKVHandler.ServeHTTP`) call
   `TriggerCorruptAlarm` only on a mismatch of two hashes of the same `(rev, compactRev)`. With
   (4), a mismatch never happens, so the alarm never fires.

## Phase 3: proofs, riskiest first

1. **Non-blocking defragmentation's catch-up** (`defragNonBlocking`, `defragdbAndTrackLastKeys`,
   `catchUpDefrag`).
   - The invariant: during the bulk phase, every key-bucket change is an append above the last
     copied key, because deletes hold `safeRangeDeleteMu`.
   - Writes to the other buckets are recopied whole.
   - This needs an mvcc fact, already in SpecPlan's text as the premise of the put rows: puts to a
     safe-range bucket are above every existing key. It must be stated as a law, if it is not one
     yet.
   - If the proof fails, the failure is a candidate bug. Go back to phase 0 with a test.
2. **The swap and crash recovery** (`finishDefrag`, `createDefragTmpDB`, `cleanupTmpDB`; the
   restart path with a leftover temporary file).
3. **Blocking defragmentation** (`defragBlocking`, `defragdb`): the same invariant, without
   concurrency.
4. **Hashing** (`mvcc/hash.go`, `backend.Hash`), then `maintenanceServer.{HashKV, Hash,
   Defragment, Status, Alarm}` and `EtcdServer.Defragment` (`bemu.RLock`, concurrent with apply).
5. **The corruption checker and its monitors** (`monitorKVHash`, `monitorCompactHash`, the
   initial check in `embed` or the driver's start), the peer route, and the `CORRUPT` alarm's
   absence.
6. **Link**, the new workload's proof, and theorem A's closure.

## Trust changes, by kind

- **Trusted CSL spec, new:** `hash/crc32`'s determinism, and nothing else if the proofs go
  through.
- **Removed:** the names-only `maintenanceServer.{Defragment, HashKV, Hash, Status, Alarm}`, the
  defragmentation's and the checker's names-only entries (#94's pin gate counts them), and the
  peer-route carve-out, if any.
- **Statement:** phase 1's diff, which needs Frans's or Upamanyu's approval.

## Risks and open questions

- **Bugs in non-blocking defragmentation.** It is new upstream code. If phase 0 finds a bug,
  there are two options: fix it in the fork (a demonstrated bug, test first) or pin the
  deployment to blocking mode until upstream fixes it. Frans decides; if he chooses blocking
  mode, `WellFormed` rejects non-blocking (the theorem shrinks).
- **`InitialCheck` and a crashed peer.** It contacts peers at boot and can fail when they are
  down. That is an error the driver must tolerate, not a panic.
- **Timing.** The checks run on tickers, which only adds interleavings. The proof needs no timing
  claim.
- **Build cost.** The proofs touch `backend` and mvcc, which are deep in the import graph. Use
  `etc/importers.py --count` before editing a shared definition.
- **Who leads.** E assigns it. Phase 0 can run in parallel with the remaining #94 work. It
  needs only Go and the harness, not the build machine.

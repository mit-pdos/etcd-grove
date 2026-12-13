---
upstream: none
checked: 2026-12-10
links: []
blocks-proof: no
---

# etcdserver (fork): a restart after a crash inside the first apply could catch the WAL up to a partial boot configuration

The candidate (#84, S0's post-84-tb-confirm): a member's apply thread applies the boot conf changes of its first
`Ready` before the raft loop saves that `Ready`, and the backend's timer commit can persist consistent index `k`,
`0 < k < bootLen`, with only the first `k` boot members in its `members` bucket. If a crash then leaves the WAL as
`wal.Create` wrote it (no state record, no entry), the fork's `catchUpWithBackend` would see `ci = k > 0 = commit`
with an empty log and write a snapshot record at `k` whose ConfState is the backend's partial membership, and the
member would restart with `k` of the voters (at `k = 1`, alone, able to elect itself).

**Why not an issue:** the state is reachable but never reaches the catch-up: refuted at the fork
`upamanyus/etcd@ffcd2bf` (go1.27.1) by reading the code and with passing tests. The code exists only on the fork
(upstream has no `catchUpWithBackend` and no `wal.Unsaved`).

**The state is reachable** (at `ffcd2bf`):
- the consistent index moves per entry: `SetConsistentApplyingIndex` before each entry
  (`server/etcdserver/server.go:1951`); each member save takes `LockInsideApply`
  (`server/storage/schema/membership.go:59`), whose unlock moves the index; `SetRaftTerm` precedes the batch
  (`server.go:992`);
- nothing keeps a commit out from between two entries: `backend.run` commits pending writes on its timer
  (`server/storage/backend/backend.go:466-481`), the batch lock is per operation, no `ForceCommit` follows a conf
  change, and the commit's `OnPreCommitUnsafe` saves the current index (`server/storage/hooks.go:45-46`). The same
  window, at `k = bootLen`, is `etcd-first-start-backend-ahead-of-unsaved-wal.md`.

**The guard is load-bearing:** `bootstrap` (`server/etcdserver/bootstrap.go:76-100`) asks `wal.Unsaved`
(`server/storage/wal/unsaved.go:36-97`) first; on a WAL no `Save` completed it removes the backend durably and
discards the WAL, and bootstraps as a first start. `bootstrapWALFromSnapshot`, hence `catchUpWithBackend`, runs only
on a WAL `Unsaved` does not call unsaved, and once any `Save` completed the first was the boot `Ready`'s
(`raft.go:264`, commit `bootLen`), so the catch-up (only for `ci > commit`) never writes a commit below `bootLen`.

Tests: [`bootstrap_catchup_boot_test.go`](etcd-fork-catchup-partial-boot-confstate/bootstrap_catchup_boot_test.go),
in `server/etcdserver/` at the fork's `ffcd2bf`, beside `bootstrap_catchup_test.go` (whose `voters` and `sortedIDs` it
uses). The crash image: a WAL from `wal.Create` alone, and a backend at consistent index `k` (term 1, raft term 1
saved with it) holding the first `k` of three boot members, the local member being the first boot conf change.
- `TestCatchUpBootPartialConfChanges` (k = 1, 2): `wal.Unsaved` is true; `bootstrap` removes the backend, discards the
  WAL and starts fresh with the three boot peers, backend index 0.
- `TestCatchUpBootPartialConfChangesWithoutGuard` **pins the guard**: the restart path run on the k = 1 image without
  it (`bootstrapBackend(cfg, true)`, `bootstrapWALFromSnapshot`) writes the snapshot at 1 with the local member as the
  only voter, and raft restarts with one voter: the candidate's outcome, which only the guard prevents.

```
$ go test -count=1 -v -run TestCatchUpBootPartialConfChanges ./etcdserver/
=== RUN   TestCatchUpBootPartialConfChanges
    logger.go:146: ... INFO	removed the backend of a WAL that holds no saved state
    logger.go:146: ... INFO	discarded a WAL that holds no saved state
    bootstrap_catchup_boot_test.go:120: k=1: bootstrapped fresh: haveWAL=false, 3 peers, backend ci=0
    ...
    bootstrap_catchup_boot_test.go:120: k=2: bootstrapped fresh: haveWAL=false, 3 peers, backend ci=0
--- PASS: TestCatchUpBootPartialConfChanges (0.31s)
=== RUN   TestCatchUpBootPartialConfChangesWithoutGuard
    logger.go:146: ... INFO	backend is ahead of the WAL; bringing the WAL up to the backend's consistent index
    bootstrap_catchup_boot_test.go:146: without the guard: snapshot at 1 with voters [3264008376534837887] (of [2d4c165333422a7f 3c15d398a03e82ac 713d599ebabeb01a]), raft voters [3264008376534837887]
--- PASS: TestCatchUpBootPartialConfChangesWithoutGuard (0.15s)
PASS
```

## Proof

no: (T-b) for the raft loop's `Save` plus the guard give `walSavesBoot bootLen` for the catch-up's `Save`
(coordinator-E, #84 7592500021). The guard's `Unsaved`-error arm, where Go keeps the WAL (`bootstrap.go:89-92`), is
below.

## Notes

**`Unsaved`'s error arm.** Go keeps the WAL, so the catch-up would run if the restart's own reads succeeded. They do
not, on any error the model admits:
- *A torn first `Save`* (D1): at a mid-sector tear `Unsaved` errs, `recoverSnapshot`'s `ValidSnapshotEntries` errs on
  the same bytes, and `bootstrap` returns before the catch-up (`TestTornFirstSaveMidSector`,
  `server/storage/wal/torn_first_save_midsector_test.go` of `/shared/tmp/ps2/f12/fork-94728`;
  `etcd-wal-torn-tail-mid-sector.md`; the ledger's D1 entry, approved #84 7583426840).
- *A file-system error* (an unreadable name, a segment that does not open): excluded by the first start's premise
  `Fs.FsNoErr` (`walExistF.law`, `Proof/.../examples/etcd/dist/crash/robust/BootFirstComp.lean:221-223`, carried in
  `Wt`/`Wu`/`Wh`); `wal.Unsaved.spec`'s clean conjunct admits an error on a blank WAL only under
  `¬ FsNoErrOn` (`Spec/go_etcd_io/etcd/server/v3/storage/wal/Unsaved.lean`).
- *A complete record of an unknown type*: the WAL never writes one, but the per-byte crash can tear a type byte
  (type 0: `etcd-wal-torn-type-byte-unbootable.md`, WT-1). `ValidSnapshotEntries` ignores unknown types (no `default`
  in its switch, `wal.go:1085-1112`), so `recoverSnapshot` passes; but `bootstrapWALFromSnapshot` reads the WAL
  (`openWALFromSnapshot`, `ReadAll`) before the catch-up (`bootstrap.go:696-706`), `ReadAll` rejects the record
  ("unexpected block type", `wal.go:756-758`), which is not `io.ErrUnexpectedEOF`, and `openWALFromSnapshot` calls
  `Fatal` (`bootstrap.go:866`). A CRC record that does not match the chain ends the same way (`ErrCRCMismatch` in
  both readers, `etcd-fork-unsaved-crc-after-entries.md`).

`Unsaved`'s errors are the decoder's and the CRC check's, which `ReadAll` makes on the same records from the same
first segment (a blank WAL's snapshot is at index 0), and the file system's, which the premise excludes. The model
states the obligation as `walHaveErrF.law` (`BootFirstComp.lean:273-288`, through `bootFirstG.haveTorn.law`,
`Proof/go_etcd_io/etcd/server/v3/etcdserver/robust/BootFirstG.lean:127-133`: `bootstrapWALFromSnapshot` does not
return), an open named hypothesis until M5; the above is why it holds of the Go code. So Go does not mishandle a
state the model admits, and no fork hardening is proposed (one would be: `catchUpWithBackend` errs when the WAL holds
no state record and `ci > 0`).

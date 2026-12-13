---
upstream: none
checked: 2026-12-13
links:
blocks-proof: yes
---
# etcd: a torn type byte under a received snapshot's Save lets ValidSnapshotEntries pick that snapshot, and every restart then exits

The raft loop saves a snapshot it received from the leader (`SaveSnap`: the WAL's snapshot record at
index `j`, synced) and then the `Save` of the hard state, whose commit is at least `j`, and the
entries. If a power loss keeps that `Save`'s state record and all of its entry frames but one entry
frame's type byte (frame byte 9, left at the zero under the unsynced frame), the restart's
`ValidSnapshotEntries` reads past the type-0 record (it has no `default` arm), reads the state
record, and keeps `j`, though no read of the WAL can reach a commit at or above `j`.
`RecoverSnapshotBackend` then renames `<j>.snap.db` over `db` (when the backend's consistent index is
below `j`), and `openWALFromSnapshot`'s `ReadAll` at `j` fails with "unexpected block type 0" (its
`default` arm), which is not `io.ErrUnexpectedEOF`, so there is no `Repair`: `Logger.Fatal`, exit 1.

**Why not an issue:** it is the case of `etcd-wal-torn-type-byte-unbootable.md` (the same tear, the
same `Fatal`), with the snapshot `ValidSnapshotEntries` picks above every commit the WAL can be read
at. Nothing unsafe follows: the restart never serves the backend renamed at `j`. The WAL is never
written between the power loss and the `Fatal` (`Unsaved`, `ValidSnapshotEntries` and
`RecoverSnapshotBackend` do not write it; `ReadAll` returns before its zeroing; `Close` only syncs), so
the type-0 record is still there at every later restart, including one after a second power loss
anywhere in the restart (before or after the rename, before `ReadAll`): each picks `j` again and exits
the same way. `Repair`, if it were called, changes nothing: it accepts the type-0 record (it checks
only CRC records' values) and returns at `io.EOF`. Liveness only, as in that file (the member never
restarts without an operator), and the tear needs bytes 8-9 of a frame torn inside one aligned 8-byte
word, which the per-byte crash model allows (theorem A's crash filter `etcdCQ`: W1 exempts bytes
8-9, `W1Bytes`) and configuration C has not been seen to do.

Shown at the WAL level at the fork's `8b012706e4ed`, go1.27.3:
[`TestTornTypeRevivesDanglingSnapshot`](etcd-wal-torn-type-revives-dangling-snapshot/t3_dangling_test.go)
builds the WAL (`Create`; `Save({1,1,2}, entries 1-2)`; `SaveSnapshot({10, 2})`; `Save({2,1,10},
entries 11..)`), sets the first entry frame of the last `Save` to type 0, and over three restarts
checks: `Unsaved` false, `ValidSnapshotEntries` = `[0 10]`, `ReadAll` at 10 "unexpected block type 0"
(not `ErrUnexpectedEOF`), `Repair` true with no change, `ReadAll` the same after it, the file's bytes
unchanged. Passes (1 and 3 entries). Bootstrap's order (fork `bootstrap.go`): `Unsaved` (:89), then
`bootstrapBackend` → `recoverSnapshot` → `ValidSnapshotEntries` (:527), `RecoverSnapshotBackend`
(:557), then `bootstrapWALFromSnapshot` (:113) → `openWALFromSnapshot`'s `ReadAll` (:861) and
`Fatal` (:866); read, not run end to end.

## Proof

yes: it falsifies a justification, not theorem A. The D13 discharge of `WDOk`'s rename clause
(`notes/specs-only/ledger.md`, the `walDurCommitGe`/`WDOk` entry: "`ren := some k`: D13 from
`ValidSnapshotEntries` (`k ≤ state.Commit`)") assumes the state record that validates `k` is in the
WAL's readable history. Here it is not: `walDurCommitGe w j` is false of the WAL at rest, while the
rename at `j` happens (`notes/bootstrap-restart-s6.md`, T3). What holds instead, and persists across
crashes: the WAL's durable bytes hold a CRC-valid record of type 0 after the record of `j`, in the
last file, so `ReadAll` at any start VSE can pick fails with a non-`ErrUnexpectedEOF` error before it
writes anything. The true restatement: for the `j` VSE picks, `walDurCommitGe w j` or the WAL holds
such a type-0 record (and then every restart `Fatal`s at `openWALFromSnapshot`).

## Notes

The general fact behind it (fork `wal.go`): `ValidSnapshotEntries`, `Repair` and `ReadAll` decode the
same records in the same order from the snapshot's file on, stopping at the same point (the same
decoder checks; `isTornEntry` sees one reader in the last file in each). So whenever `ReadAll` at the
picked `j` succeeds (with or without one `Repair`, which truncates exactly where the scan stopped),
it has read every record the scan read from `j`'s file on, every one of a known type, and returns a
state record whose commit is at least that of the scan's last (the scan's last itself when it lies
after `j`'s record, as here; else the state a cut repeats at the head of `j`'s file), so at least `j`. A torn type is the only way the scan reaches
a state record `ReadAll` cannot (W1 rules out a CRC collision; any other tear before the state record
stops the scan there). The fix candidates are those of `etcd-wal-torn-type-byte-unbootable.md`.

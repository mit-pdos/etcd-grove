---
upstream: none
checked: 2026-12-11
links: [nonissues/etcd-fork-unsaved-crc-after-entries.md, nonissues/etcd-wal-torn-type-byte-unbootable.md, nonissues/etcd-wal-torn-tail-mid-sector.md]
blocks-proof: no
---
# wal (fork): Unsaved reports a torn first Save whose next record's Type byte is zero as saved

The fork's `wal.Unsaved` (which upstream etcd does not have) reads a WAL's records and says whether a `Save` was
made. Suppose a crash tears a first `Save` so that a record after an entry record keeps every byte but its `Type`
value byte, which is still zero: the state record ending the `Save`, or the `Save`'s second entry record. That
record decodes as a `Type`-0 record. Its CRC is valid, because the CRC covers `Data` only. `Unsaved` tests
`entries && rec.GetType() != EntryType` before its `switch` rejects the unknown type, so it answers `(false, nil)`:
saved, no error.

Bootstrap (`bootstrap.go:89-113` at etcd `8b012706e`) then keeps the WAL and takes the restart path.
`openWALFromSnapshot`'s `ReadAll` fails with `unexpected block type 0`, which is not `io.ErrUnexpectedEOF`, so
`bootstrap.go:866` calls `Fatal` ("failed to read WAL, cannot be repaired"). The member stops where it could have
started afresh: the WAL holds no `Save`. Raft never restarts on an empty log. The same class as
`etcd-fork-unsaved-crc-after-entries.md`, whose fix (200aead) validates CRC records first but not the type.

**Why not an issue:** the code exists only on the fork (`Unsaved`, `server/storage/wal/unsaved.go:36`), not upstream.
Such a record arises only from the per-byte crash model (the stock-ext4 configuration), with bytes torn within a sector.

**Reproduction** (fork at `8b012706e`, files outside the fork's history:
`/shared/tmp/zeldovich-proving-3/raftcrash/etcd-8b01/server/storage/wal/`):
- `unsaved_type0_test.go`, `TestUnsavedType0RecordAfterEntries`: writes the state record's frame with `Type` 0 and
  the chain's CRC after one entry record. It fails: `Unsaved` answers `(false, nil)`, and `ReadAll` fails with
  `unexpected block type 0`.
- `torn_first_save_sweep_test.go`, `TestTornFirstSaveSweep`: tears a first `Save` (two entries, a state record:
  bytes `[64, 152)` of segment 0) in two shapes:
  - prefix tears, zero from byte `k` on: 89 cases, 88 of them torn;
  - single-byte tears: one byte zero, the rest written.
  It records what `Unsaved` answers:
  - `(false, nil)` only for the untorn `Save` and for the two single-byte tears of a `Type` value byte after an
    entry record (`k = 105`, the second entry; `k = 137`, the state record). Both make `ReadAll` fail with
    `unexpected block type 0`.
  - `(true, nil)` or an error for every other tear.
  - Many prefix tears answer an error (`proto: cannot parse`, `walpb: crc mismatch`). A partially written frame
    whose zeros do not fill a whole 512-byte sector chunk is not recognized as torn by `isTornEntry`. That is the
    spec's hard-stop arm (`walDecStopI`), unchanged here.

## Proof

no. The `Fatal` is zap's `Fatal`, which is `AngelicExit` (`notes/robustness.md`, "An exit is a safe run"), and
`Robust` allows it. The proof already carries this case as an allowed failure: case (D) of `memberAreasLeft`
(`walAreaTornA`), `bootFirstG.haveWAL_hard` (`robust/BootFirstHardPath.lean`, `robust/BootFirstHard.lean`), where
`Unsaved`'s pin mints `walDecStopI`, or the torn `walTornI`, and the `haveWAL` path ends in `Fatal` or a returned
error. (Corrected 2026-12-11: this section first said it blocks `etcd_robust`.) It is a liveness gap: the member
never restarts without an operator. It is the fork-side form of WT-1 (`etcd-wal-torn-type-byte-unbootable.md`),
whose notes proposed this `Unsaved` change, untested. This file's tests are that test. The sub-sector cuts the sweep
finds (`proto`/CRC errors) are `etcd-wal-torn-tail-mid-sector.md`'s first-`Save` case (`TestTornFirstSaveMidSector`).

## Notes

Suggested fork fix (to be decided): in `Unsaved`, check the record type before `entries && type != EntryType`.
- Either a type outside the known ones answers `(true, nil)` as a torn tail (the per-byte model's `Type`-0 record
  after entries can only be a torn one);
- or it answers an error, as the `default` arm does before any entry record.
The first lets the member start afresh. The second still stops it, now through an error that bootstrap returns.
Found by raftcrash, 2026-12-11.

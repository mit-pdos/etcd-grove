---
upstream: none
checked: 2026-12-09
links: []
blocks-proof: yes
---
# wal (fork): Unsaved reports a WAL with a bad CRC record after its entries as saved

The fork's `wal.Unsaved` (which upstream etcd does not have) reads a WAL's records and says whether a `Save` was
made. When a CRC record follows the entry records of an interrupted first `Save`, and its CRC does not match the
chain, `Unsaved` answers `(false, nil)`: saved, no error. So bootstrap keeps the WAL instead of discarding it. The
failure is safe: `ReadAll` then meets the same record and fails with `ErrCRCMismatch`, and `openWALFromSnapshot`
calls `Fatal`. But the answer is wrong, and the member stops where it could have started afresh. Fixed in the fork.

Cause: the decoder returns CRC records without checking them (`decoder.go`). `Unsaved` tested
`entries && rec.GetType() != EntryType` before its `CrcType` case validated the record against the chain, so such a
record counted as "a record after the entries".

**Why not an issue:** the code exists only on the fork (`goose-lean-embedunsaved/2026-12-08`, `94728676f`), not
upstream. Such a record is not written by the WAL itself: a crash can leave one only by tearing bytes inside a
frame of another type (the model's per-byte crash, within a sector). `TestUnsavedCRCRecordAfterEntries` (on the fix
branch, `server/storage/wal/torn_save_test.go`) writes the frame directly and fails before the fix:
`Expected error with "walpb: crc mismatch" in chain but got nil.`

## Proof

yes: `wal.Unsaved.spec`'s U1 conjunct (on an untouched, not torn WAL, `(false, nil)` is impossible; ledger
2026-12-09, "hNS H7 vse-wo", "U1's gap") is false of the unfixed code. Fixed in the fork: branch
`goose-lean-unsaved-crc/2026-12-09`, 200aead on 94728676f, where `Unsaved` validates a CRC record first and
returns `ErrCRCMismatch` (the error arm, the open law `haveErr`).

## Notes

Coordinator-E approved the fork fix (option (a) of the ledger entry) on 2026-12-09, relayed by the H7 lead.

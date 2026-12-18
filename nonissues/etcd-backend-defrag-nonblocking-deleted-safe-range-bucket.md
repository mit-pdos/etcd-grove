---
upstream: none
checked: 2026-12-18
links:
blocks-proof: no
---

# backend: a safe-range bucket deleted during a non-blocking defragmentation's bulk copy comes back

If the `key` bucket (the only registered safe-range bucket) were deleted while a non-blocking defragmentation is
bulk-copying the database, the defragmented file would still hold the bulk copy's `key` bucket: the deleted bucket
and its contents come back after the swap.

**Why not an issue:** no test (code reading), and unreachable as etcd uses the backend: etcd never deletes the `key`
bucket. The only caller of `UnsafeDeleteBucket` is `TrimClusterFromBackend` (`schema/membership.go:70`), on the
`Cluster` bucket, which is not safe-range; only a hypothetical internal caller deleting `key` could reach it.

## Proof

no: the backend's `batchTxBuffered.UnsafeDeleteBucket` spec has the premise `P.SB bi.name = false` (no safe-range
bucket is deleted), which its one caller meets; the session invariant's `sbKeep` records that a safe-range bucket
present at the last commit is still present, and the defragmentation mark's `markFacts` carries it to the swap,
where `catchUpOk_of_mark` uses it (ledger, 2026-12-18, gap 8).

## Notes

Code (the pinned fork, `server/storage/backend/backend.go`): `defragNonBlocking` (`:703-803`) holds
`safeRangeDeleteMu` for the whole call, which excludes the safe-range buckets' key deletes (`Compact`) but not
`UnsafeDeleteBucket`; its bulk copy `defragdbAndTrackLastKeys` copies `key` up to a last key, and `catchUpDefrag`
(`:969-1042`) iterates only the live database's buckets (`c.First()`/`c.Next()` over `tx.Cursor()`), so a `key`
bucket gone from the live database is never visited and the bulk copy's stays in the new file. With verification
on, `verifyBulkCopyConsistency` (`:1047`) would fail on the missing bucket (`hashBucketUpToKey`'s "bucket not
found"); it is off in production. Found while proving `defragNonBlocking` (#92, landing 2a-bis).

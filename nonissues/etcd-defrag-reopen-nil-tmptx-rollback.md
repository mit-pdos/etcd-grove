---
upstream: none
checked: 2026-12-17
links:
blocks-proof: no
---
# backend: defragmentation's deferred `tmptx.Rollback()` on a nil `tmptx` after a failed mid-copy `Begin(true)`

`defragdb` (`backend.go:805`) and the fork's `catchUpDefrag` (`backend.go:969`) commit the temporary
database's write transaction every `limit` entries and reopen it with `tmptx, reopenErr =
tmpdb.Begin(true)`; on `reopenErr != nil` they return it, and their deferred `if err != nil {
tmptx.Rollback() }` then calls `Rollback` on the nil `*bolt.Tx`, which dereferences it
(`tx.managed`) and panics. (`defragdbAndTrackLastKeys` checks `tmptx != nil` and is safe.)

**Why not an issue:** unreachable. bbolt's `Begin(true)` fails only if the database is read-only, not
open, or has lost its mapping (`db.data == nil`, `beginRWTx`, bbolt v1.5.0 and the fork
`upamanyus/bbolt@19e0771281fa`). The temporary database is opened writable by the defragmentation,
used by this goroutine alone and not closed during the copy; its mapping is lost only by a failed
`mmap`, whose only caller after `Open` is `allocate` inside the write transaction's `Commit`, which then
fails, so the code returns the commit error instead of reopening (and the deferred `Rollback` of that
closed transaction returns `ErrTxClosed`). Right after a successful `Commit` the mapping is intact. The
test `etcd-defrag-reopen-nil-tmptx-rollback/` exhausts the temporary database's `MaxSize` at every point
of a copy with `limit = 1` (a commit and reopen after every entry): 126 runs fail, every one with
`ErrMaxSizeReached` from the commit or put, none from the reopen, and none panics.

## Proof

no: the defragmentation's proof needs bbolt's `Begin(true)` not to fail on a database whose last
`Commit` succeeded, which bbolt's `DB.Begin.spec` does not say today (its error branch is
unconditional); a refinement, proved from bbolt's code, is proposed to the coordinator (#92) before
any spec changes.

## Notes

A one-line guard (`if err != nil && tmptx != nil`, as `defragdbAndTrackLastKeys` has) would make the
code robust to a future bbolt that can fail there; not a fix the proof needs if the refinement holds.

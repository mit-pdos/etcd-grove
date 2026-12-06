---
upstream: none
checked: 2026-12-04
links:
  - etcd-io/etcd#10219 issue closed: related: why the raft goroutine calls `Sync` before `Release` for a received snapshot (the hard state must be durable before old WAL data goes); this is a way that `Sync` returns nil without it
blocks-proof: no
---

# wal: after a failed write, `Sync` returns nil although an earlier `Save` was never written

When one WAL write fails (a full disk or quota past the segment's preallocation, or a file-size limit), the
records another goroutine had saved without syncing are thrown away with it, and the next `Sync` returns
nil although they never reached the disk. etcd's server reaches it on a follower that receives a snapshot
while its apply goroutine is taking its own: the raft goroutine saves the received snapshot's hard state
(not synced: same term and vote, no entries), the apply goroutine's snapshot write fails, and the raft
goroutine's `Sync` ("Force WAL to fsync its hard state before Release()") returns nil, so it goes on to
release the old WAL data. The hard state on disk keeps the old commit index.

**Expected:** `WAL.Sync` should return nil only when everything saved before it is durable, as its use
before `Release` in `raft.go` relies on; a WAL that cannot tell what reached the file should fail the
later calls instead.

**Impact:** a member whose WAL write fails, which needs a full disk or quota past the tail segment's
preallocated 64 MB, or an operator's `RLIMIT_FSIZE` (an `EIO` that aborts the file system also fails the
raft goroutine's `fdatasync`, which exits). What is lost is a commit index: the apply goroutine panics right
after its failed snapshot write, the raft goroutine sends no acknowledgement for the received snapshot
first (it blocks on its second `notifyc` send, which the dead apply goroutine never reads), and at restart
the member drops the received snapshot's record (its index is above the durable commit) and starts from
its previous snapshot, with the log and commit it had before; the leader sends the snapshot again. One
worse outcome remains, and it is improbable: between the raft goroutine's `Release` and the process exit
(milliseconds), the WAL segments below the received snapshot are unlocked, and if the purge goroutine's
30-second tick falls in that window with more than `--max-wals` (5) segments, it can delete the segment the
previous snapshot needs; the member then refuses to start ("failed to open WAL"), as in etcd-io/etcd#10219,
with nothing silently lost. All releases with the shared page buffer (unchanged since 2016).

**Reproduction:** `TestStorageSyncAfterFailedSnapshotWrite` in
[`issues/etcd-wal-flush-error-drops-buffered-state/flush_error_test.go`](etcd-wal-flush-error-drops-buffered-state/flush_error_test.go),
copied (as `zz_flush_error_test.go`) into `server/storage` at
etcd-io/etcd@ea8b59433d82e8fc3f1365618740395e0028bd03 (2026-10-16, `main`), go1.27.3 linux/amd64. It drives
`storage.Storage` in the raft goroutine's and the apply goroutine's order (save entries with commit 10;
`SaveSnap` a received snapshot at 100; `Save` the hard state with commit 100, not synced; the apply
goroutine's `SaveSnap` at 10 with the tail's next write failing, `RLIMIT_FSIZE` at the tail's offset and
`SIGXFSZ` ignored; the raft goroutine's `Sync` and `Release`), then reopens the WAL read-only as a restart
does:

```
$ (cd server && go test ./storage -run '^TestStorageSyncAfterFailedSnapshotWrite$' -count=1 -v)
    zz_flush_error_test.go:162: apply goroutine: SaveSnap failed: write .../0000000000000000-0000000000000000.wal: file too large (the server panics here)
    zz_flush_error_test.go:169: raft goroutine: Sync returned nil; it now calls Release(100)
    zz_flush_error_test.go:192: restart: valid snapshots 1, starting at index 0, hard state commit 10, 10 entries
    zz_flush_error_test.go:195: Sync returned nil, but the WAL's hard state has commit 10, not the 100 saved before it
--- FAIL: TestStorageSyncAfterFailedSnapshotWrite (0.11s)
FAIL	go.etcd.io/etcd/server/v3/storage	0.156s
```

**Cause:** `PageWriter.flush` sets `bufferedBytes = 0` whatever `Write` returns
([pagewriter.go#L107-L115](https://github.com/etcd-io/etcd/blob/ea8b59433d82e8fc3f1365618740395e0028bd03/pkg/ioutil/pagewriter.go#L107-L115)),
and the encoder's buffer is shared by every writer of the WAL
([encoder.go#L110-L114](https://github.com/etcd-io/etcd/blob/ea8b59433d82e8fc3f1365618740395e0028bd03/server/storage/wal/encoder.go#L110-L114)).
`Save` returns with records still buffered when no sync is needed
([wal.go#L1000-L1042](https://github.com/etcd-io/etcd/blob/ea8b59433d82e8fc3f1365618740395e0028bd03/server/storage/wal/wal.go#L1000-L1042));
`SaveSnapshot` flushes them with its own record and returns the error
([wal.go#L1044-L1067](https://github.com/etcd-io/etcd/blob/ea8b59433d82e8fc3f1365618740395e0028bd03/server/storage/wal/wal.go#L1044-L1067));
`Sync` then flushes an empty buffer and `fdatasync`s
([wal.go#L874-L903](https://github.com/etcd-io/etcd/blob/ea8b59433d82e8fc3f1365618740395e0028bd03/server/storage/wal/wal.go#L874-L903)).
The server's order: the raft goroutine's `SaveSnap`, `Save`, `Sync`, `notifyc`, `ApplySnapshot`, `Release`
([raft.go#L246-L285](https://github.com/etcd-io/etcd/blob/ea8b59433d82e8fc3f1365618740395e0028bd03/server/etcdserver/raft.go#L246-L285)),
the second `notifyc` before a follower's send
([raft.go#L297-L324](https://github.com/etcd-io/etcd/blob/ea8b59433d82e8fc3f1365618740395e0028bd03/server/etcdserver/raft.go#L297-L324)),
and the apply goroutine's snapshot, concurrent with the next `Ready`
([server.go#L978-L991](https://github.com/etcd-io/etcd/blob/ea8b59433d82e8fc3f1365618740395e0028bd03/server/etcdserver/server.go#L978-L991),
[server.go#L2115-L2123](https://github.com/etcd-io/etcd/blob/ea8b59433d82e8fc3f1365618740395e0028bd03/server/etcdserver/server.go#L2115-L2123)).
At restart, `ValidSnapshotEntries` drops snapshot records above the durable commit
([wal.go#L690-L697](https://github.com/etcd-io/etcd/blob/ea8b59433d82e8fc3f1365618740395e0028bd03/server/storage/wal/wal.go#L690-L697)).

## Proof

no: the file extension's premise "no I/O error on the files `S` covers" (`GooseLang/Ext/Fs/Assumptions.lean`,
`noIoErr`) excludes `ENOSPC`, `EDQUOT` and `EIO` on a write that could land a byte, and `EFBIG` at
`maxBytes` is excluded with it (the proposed `maxBytes` stall, etcd-grove-03 #50 7422093252, pending the
user's OK; until then the fork's cuts, fixes 0007 and 0009, keep the tail far below it). The failing
`SaveSnapshot` also makes the apply goroutine panic, which a robustness theorem excludes anyway. The
same test fails at upamanyus/etcd@d60ae0595 (the pinned fork), where `Release` for a received snapshot
runs in the apply goroutine's `applySnapshot` (`server.go:1123`), which a dead apply goroutine never
reaches: so the fork has the lost commit index but not the purge-window failure.

## Fix

None filed. What would change: `PageWriter.flush` keeps the bytes not written (`copy(pw.buf,
pw.buf[n:bufferedBytes])`, `bufferedBytes -= n`) so that a retried flush writes them or fails again; or the
WAL remembers a failed write (`w.err`) and fails every later `Save`, `SaveSnapshot` and `Sync` with it.

## Notes

Found by `wal-stuck` (the WAL's proof under write errors, `notes/wal-units/stuck.md` on branch
`wal-stuck/2026-12-04`), whose shorter non-issue draft this replaces; filed in `issues/` at etcd-grove-03's
request (#50 7422124587). Not reported upstream.

---
upstream: none
checked: 2026-12-09
links: []
blocks-proof: no
---

# etcd: restoring a snapshot's backend relies on `rename` being crash-atomic, which POSIX does not promise

After a crash during a restart's snapshot restore, etcd assumes the disk shows either the old backend with the snapshot
file still in `member/snap`, or the snapshot's file at `member/snap/db`. It never expects the snapshot file to be gone
while `db` is still the old backend. `RecoverSnapshotBackend` (the restart path, `bootstrap.go:534`) calls
`OpenSnapshotBackend` (`server/storage/backend.go:66-79`). That function renames `member/snap/<index>.snap.db` onto
`member/snap/db` (line 71), then fsyncs `member/snap` (`syncDir`, line 75; lines 127-138). If a crash between the rename
and the fsync left the source's entry removed but the destination's not replaced, the next restart would find the
backend below the snapshot's index and no `.snap.db`. `DBFilePath` returns `ErrNoDBSnapshot` (`api/snap/db.go:102-119`),
`bootstrap` panics ("failed to recover v3 backend from snapshot", `bootstrap.go:535`), and the member does not start.
The snapshot's data is gone locally, so the member must be replaced or resynced. `wal.Create` relies on the same
ordering for its directory swap (`Rename(tmp, dir)`, `server/storage/wal/wal.go:370`, then the parent's fsync, `:269`).
All references are at the fork `upamanyus/etcd` `94728676f` (the pinned etcd).

**Why not an issue:** a precondition etcd's target meets, not promised by POSIX or the man pages.
- rename(2) promises atomicity only to concurrent observers, and says that when overwriting "there will probably be a
  window in which both oldpath and newpath refer to the file being renamed". It says nothing about crashes.
- fsync(2) NOTES: "Calling fsync() does not necessarily ensure that the entry in the directory containing the file has
  also reached disk. For that an explicit fsync() on a file descriptor for the directory is also needed." So before the
  directory fsync the rename may be lost, which is harmless: the old backend and the snapshot file are both still there,
  and the restart restores the snapshot again.
- Excluding the mixed state (source gone, destination old) needs the file system to keep or drop a rename as a whole at
  a crash. ext4 does: a rename is one jbd2 transaction, committed whole and in order. That is this repository's
  configuration C (Linux 7.0, ext4 with defaults), recorded as the environment assumption
  `examples/osfs/semantics/env_journal_order.go` (measured on C, `notes/axiom-review/fs-v2-r5.md` B1) and, for
  `wal.Create`, `examples/osfs/semantics/meta_wal_create.go`.
- A file system without that ordering may not meet it.

Found by code reading while specifying the snapshot restore's crash behavior (M′, the crash-aware
`OpenSnapshotBackend.spec` planned after D10, issue #92). The mixed state itself has no test (no file system at hand
produces it). The two crash images that rename(2) and fsync(2) do allow, the rename lost and the rename kept, are tested:
`TestRestartCrashInSnapshotBackendRename` in [`etcd-rename-crash-atomic-journal-order/`](etcd-rename-crash-atomic-journal-order/bootstrap_snaprename_crash_test.go),
copied into `server/etcdserver` at the fork `upamanyus/etcd` `94728676f`, go1.27.1 (2026-12-10). It builds the disk
just before `OpenSnapshotBackend` at a restart: the WAL's newest snapshot record at 10, the old backend at consistent index 5,
and `0…0a.snap.db` saved by `SaveDBFrom` at index 10. Then it boots `bootstrapBackend` from each image. Image A, the rename
lost (also what a crash before the rename, or a second crash in the same window, leaves): "Recovering from snapshot
backend" (consistent index 5 < 10), and the rename is done again. Image B, the rename kept: "Skipping snapshot backend"
(10 ≤ 10). Both come up at consistent index 10 with the snapshot's content and no `.snap.db` left. PASS (0.24s).

## Proof

no: the proofs are for configuration C, whose semantics (the file extension's `MachineCrash` over journal order,
`DirSync`'s commit of every logged operation) keep the rename whole; `OpenSnapshotBackend.spec`'s crash-aware form (M′)
names that assumption and its semantics example (the coordinator's ruling, 2026-12-09: only promises the man page
disclaims are removed from the semantics).

## Notes

The other mixed state, both names on the snapshot's file, is benign: the restart finds the backend at the snapshot's
index, skips the restore, and the leftover `.snap.db` is removed by a later `ReleaseSnapDBs`. Upstream searched
(etcd-io/etcd issues and PRs, "snap.db rename", "syncDir OpenSnapshotBackend"): nothing.

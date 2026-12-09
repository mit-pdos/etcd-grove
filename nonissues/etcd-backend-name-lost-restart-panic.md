---
upstream: none
checked: 2026-12-09
links: []
blocks-proof: no
---

# etcd: a crash that loses the first boot's backend file after a local snapshot makes the restart panic

A first boot creates `member/snap/db` through `bolt.Open` (`O_CREATE`) and never syncs the
directory `member/snap` afterwards (`nonissues/bbolt-create-dir-not-synced.md`): `fileutil.TouchDirAll`
(`server/etcdserver/bootstrap.go:211`) creates the directory before the file exists, a local
snapshot (`EtcdServer.snapshot`, `storage.SaveSnap`, `server/storage/storage.go:59-70`) writes only
the WAL's snapshot record, and the only sync of that directory is
`Snapshotter.SaveDBFrom`'s (`snap/db.go:61,76`), which runs only for a snapshot received from the
leader. Under POSIX as written (and OsFs's crash model, D4), a crash may then drop the file's name
while the WAL keeps its fsynced snapshot record at index `k > 0`.

The restart then panics instead of recovering from the WAL: `recoverSnapshot`
(`bootstrap.go:449-482`) opens the WAL's newest valid snapshot record `k`; the backend is absent, so
`beExist` is false and its consistent index is taken as `0 < k`; `RecoverSnapshotBackend` calls
`OpenSnapshotBackend`, whose `DBFilePath(k)` finds no `k.snap.db` (a local snapshot makes none), and
`cfg.Logger.Panic("failed to recover v3 backend from snapshot")` fires. The member cannot restart
until an operator intervenes. Before the first local snapshot the restart replays the WAL from
index `0`, as `bbolt-create-dir-not-synced.md` says; after it, it does not.

**Why not an issue:** it relies on behavior `fsync(2)` disclaims (a file's fsync making its directory
entry durable); not observed on C (ext4's `fdatasync` of the new file commits the journal transaction that
created its name: measured for bbolt's `Open`, `bbolt-create-dir-not-synced.md`). Under C's directory-sync
model (a directory's fsync commits every earlier metadata change) `wal.Create`'s fsync of `member/` also makes
the name durable, but fsync(2) promises that only for `member/`'s own entries. Fixed in the goosed fork
(2026-12-09, `upamanyus/etcd` `ffcd2bf` on `goose-lean-unsaved-crc/2026-12-09`, pending the pin bump):
`bootstrapBackend` fsyncs `member/snap` right after `OpenBackend` creates the file (`syncBackendDir`). Found
by code reading; no test fails on C, and a fault-injecting file system needs `/dev`.

## Proof

no, with the fork fix: `bootstrapBackend`'s own directory sync commits the create's entry, so a crash after it
keeps `member/snap/db` without any promise of a file's fsync (`bootstrapBackend*`'s proofs take the call over
the retranslation at the fix). Before 2026-12-09 it was `yes, pending a decision` (the specs stated the file's
possible loss; options in `notes/specs-only/verify/repair5-crash.md`, New decisions; the fork fix was the
third).

## Notes

A fix in etcd: `fileutil.Fsync` of `cfg.SnapDir()` after `OpenBackend` creates the file (the
`beExist == false` path of `bootstrapBackend`), as the WAL does for its directory in `wal.Create`.

---
upstream: none
checked: 2026-12-09
links: []
blocks-proof: no
---

# etcd: the member directory is never made durable, so a crash can lose a member's whole data

`bootstrap` creates the data directory and `member/` with `fileutil.TouchDirAll`
(`server/etcdserver/bootstrap.go:64,68`), which is `os.MkdirAll` followed by writing and
removing a `.touch` file (`client/pkg/v3/fileutil/fileutil.go:36-68`): it never fsyncs a
directory. The only fsync of a directory that holds `member/`'s entries is `wal.Create`'s fsync
of `member/` itself (`server/storage/wal/wal.go:202,225`), which makes `member/wal` and
`member/snap` durable inside `member/` but not `member/` inside the data directory. Nothing else
in the server syncs the data directory (the other directory fsyncs are the WAL directory's, at a
segment cut, `wal.go:879`, and `Snapshotter.SaveDBFrom`'s of `member/snap`, `snap/db.go:126-131`).

Under POSIX as written, where a new directory entry is durable only after an fsync of the
directory holding it, a power loss at any time after a first boot may drop `member/` and with it
the WAL, the backend and the snapshots, though every write was acknowledged after an fsync of the
WAL. The restart then finds no WAL (`wal.Exist` is false) and boots the member as a new one: a
single-member cluster started with `--initial-cluster-state=new` silently starts an empty cluster,
and a member of a larger cluster fails to start ("member has already been bootstrapped").

**Why not an issue:** it relies on behavior `fsync(2)` disclaims (a file's or a subdirectory's fsync making
the entries of the directories on its path durable); not observed on the stock-ext4 configuration (on ext4 an fsync commits the
journal transaction holding the earlier `mkdir`s). Found by code reading (`notes/specs-only/verify/F2-crash.md`,
N3); no test fails on the stock-ext4 configuration, and a fault-injecting file system that drops the entry needs `/dev`.

## Proof

no, under the stock-ext4 configuration's documented directory-sync assumption: the Linux file extension's `DirSync`
commits every logged metadata entry (the stock-ext4 configuration's journal, `GooseLang/Ext/Fs/Impl.lean`; kept as an assumption of
the stock-ext4 configuration by the PI's 2026-12-09 decision, which removed only the file-fsync promise), so `wal.Create`'s
fsync of `member/` commits `member/`'s own creation too. Under fsync(2) alone that fsync makes only `member/`'s
entries durable, and the D7 decision (`notes/specs-only/open-questions.md`) stands: a fork fix syncing the data
directory, or an environment premise. Before 2026-12-09 it was `yes, pending a decision`.

## Notes

The same holds of the WAL's first segment file: it is created in `member/wal.tmp`, whose entries are
never fsynced before the rename, and `member/wal` itself is fsynced only at the first segment cut
(`wal.go:879`), so under POSIX `member/wal` may come back without its `.wal` file (which `wal.Exist`
also reads as no WAL). A fix in etcd: `fileutil.Fsync` of each directory `TouchDirAll` creates, and
of its parent, after creating it (and of the WAL directory after `wal.Create`'s rename), as
`wal.Create` already does for `member/`.

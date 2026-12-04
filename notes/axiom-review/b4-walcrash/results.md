# b4-walcrash: etcd's first start over a crashed WAL (2026-12-04)

Evidence for condition 1 of #50 comment 7416967665 (the B4 widening of `bootstrap.wp_proof_dist` over
`wal.bootResLeftD`'s case (C), `walAreaUnnamedA`), and the two counterexamples kept as tests (WN-1:
`walNamed` stays in `walAreaBlankA`; WT-1: the never-torn wand stays). The scenarios and their Lean
names: `examples/osfs/semantics/doc.go`, "etcd's first start over a crashed WAL". The program:
`examples/osfs/semantics/walcrash/main.go` (etcd's real `etcdserver.NewServer`, at the pinned fork
`d60ae05`; a crash is a ptrace kill at the entry of the first `fsync(2)` after the process's first
successful rename, the fd printed: it is the WAL's parent, `member`); the driver `run-on-c.sh`.

## Run 1 (2026-12-04): kill variants only, NOT on checked C

Host: this session's machine, kernel `7.0.0-1014-aws`, go1.27.3 (the binary), the workdir on `/shared`
(ext4). **No loop device can be made here** (`losetup: device node … is lost`), so `mkfs-mount.sh`
fails, and `check.sh` on `/shared` fails (`dumpe2fs` reads nothing; `/proc/fs/ext4` options lack
`data=ordered`, `dioread_nolock`, `delalloc`, `barrier`). So this run is preliminary:
`NOLOOP=1 run-on-c.sh /shared/tmp/ev1run`. A kill keeps the page cache, so the K outcomes depend on
the visible tree only, not on the filesystem's durability rules; the power-loss variants P0/P1 (which
do) did not run.

| scenario | crash state (visible) | restart (`NewServer`) | verdict |
|---|---|---|---|
| create-K: first start killed in `Create`'s rename→parent-fsync window | `member/wal` (blank WAL), `db` (fresh) | `Exist` true, `removeBackendDurably`, `Discard`, `starting local member` (fresh) | PASS: `inspect` equal to a fresh start's (tree, WAL sha, every bucket) |
| discard-K: restart over a blank WAL killed in `Discard`'s rename→`syncDir` window | `member/wal.tmp`, no `wal`, `db` absent | `Exist` false, fresh | PASS: equal to a fresh start's |
| wn1: populated `db` (Put via `Start`), WAL removed, `Create`, `Discard` killed after its rename | `wal.tmp`, no `wal`, `db` with `key` 1, `members` 1, `meta` 4 | `Exist` false, no removal, fresh branch | counterexample REPRODUCED: `key` keys=1 after the fresh-branch start |
| wt1: blank WAL; `Save(Commit 1)`, `Save(Commit 5)`, `SaveSnapshot(Index 5)`; A's Type byte set to 0 | `Unsaved` = `unexpected block type 0`; `ValidSnapshotEntries` = [(0,0) (5,0)] | WAL kept (warn), restart branch, `failed to find [SNAPSHOT-INDEX].snap.db`, `Logger.Panic` "failed to recover v3 backend from snapshot", exit 2 | counterexample REPRODUCED |

Notes:
- WT-1's text writes `SaveSnapshot({Index:5})`; the fork's `SaveSnapshot` refuses a non-initial
  snapshot without a ConfState ("Saved (not-initial) snapshot is missing ConfState"), so the test adds
  one. Nothing else changes.
- WT-1's tear is **built** (one byte set to 0 in the closed segment), not crashed into: on C a page is
  written back whole from the page cache in 512-byte atomic sectors, and A, B and S share one page with
  A written first, so no crash of C loses A's Type byte while keeping B and S. The test shows the
  consequence of the state the model admits, which is what the wand excludes.
- Nothing contradicts the widening.

## Still to run: on a host of configuration C (e.g. fk-lean2, where fs-link ran)

`examples/osfs/semantics/walcrash/run-on-c.sh WORKDIR` (no `NOLOOP`): needs sudo and loop devices; makes
one C filesystem per scenario with `mkfs-mount.sh`, checks it with `check.sh` (stops if not C), and runs
create-{K,P0,P1}, discard-{K,P0,P1}, wn1, wt1. P0 mounts `commit=300` and copies the image while the
process is stopped at the fsync (the rename uncommitted); P1 mounts `commit=1` and copies 3 s into the
stop (the rename committed); each copy is recovered by `c_recover` and mounted before the restart. Each
scenario prints `VERDICT (on C: yes) …`. The P paths are untested (no loop device here).

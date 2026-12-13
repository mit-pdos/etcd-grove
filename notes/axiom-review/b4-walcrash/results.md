# b4-walcrash: etcd's first start over a crashed WAL (2026-12-04)

Evidence for condition 1 of #50 comment 7416967665 (the B4 widening of `bootstrap.wp_proof_dist` over
`wal.bootResLeftD`'s case (C), `walAreaUnnamedA`), and the two counterexamples kept as tests (WN-1:
`walNamed` stays in `walAreaBlankA`; WT-1: the never-torn wand stays). The scenarios and their Lean
names: `examples/osfs/semantics/doc.go`, "etcd's first start over a crashed WAL". The program:
`examples/osfs/semantics/walcrash/main.go` (etcd's real `etcdserver.NewServer`, at the pinned fork
`d60ae05`; a crash is a ptrace kill at the entry of the first `fsync(2)` after the process's first
successful rename, the fd printed: it is the WAL's parent, `member`); the driver `run-on-stock-ext4.sh`.

## Run 1 (2026-12-04): kill variants only, NOT on a checked stock-ext4 file system

Host: this session's machine, kernel `7.0.0-1014-aws`, go1.27.3 (the binary), the workdir on `/shared`
(ext4). **No loop device can be made here** (`losetup: device node … is lost`), so `mkfs-mount.sh`
fails, and `check.sh` on `/shared` fails (`dumpe2fs` reads nothing; `/proc/fs/ext4` options lack
`data=ordered`, `dioread_nolock`, `delalloc`, `barrier`). So this run is preliminary:
`NOLOOP=1 run-on-stock-ext4.sh /shared/tmp/ev1run`. A kill keeps the page cache, so the K outcomes depend on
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
- WT-1's tear is **built** (one byte set to 0 in the closed segment), not crashed into: on the stock-ext4 configuration a page is
  written back whole from the page cache in 512-byte atomic sectors, and A, B and S share one page with
  A written first, so no crash of the stock-ext4 configuration loses A's Type byte while keeping B and S. The test shows the
  consequence of the state the model admits, which is what the wand excludes.
- Nothing contradicts the widening.

## Run 2 (2026-12-04): every scenario, on a checked stock-ext4 file system (fk-lean2)

Host fk-lean2, kernel `7.0.0-1018-aws` (x86-64, no swap), e2fsprogs 1.47.2; the binary built with
`GOTOOLCHAIN=go1.27.3` (`go version` of it: go1.27.3; the script's `host:` line prints the host's
default `go`, 1.27.1, which only ran the toolchain switch). Sources: `git archive` of 139f727c25
(`examples`, `third_party`, `models`, `notes/axiom-review/fs-config`). Run
`run-on-stock-ext4.sh ~/grove/ev/work` at 16:23 UTC, one fresh 1 GiB loop filesystem per scenario
(`stock_mkfs`/`stock_mount`), each passing `check.sh` before use: `… is C (kernel 7.0.0-1018-aws, ext4, block
size 4096, options …,dioread_nolock,…,delalloc,…,journal_checksum,barrier,…,commit=N,…,data=ordered,…)`,
with `commit=5` (default) for K, wn1, wt1, `commit=300` for P0, `commit=1` for P1. Raw output:
`out/run-on-c-2026-12-04.txt`.

| scenario | crash state (after recovery, for P) | restart (`NewServer`) | verdict line |
|---|---|---|---|
| create-K | `member/wal` (blank WAL, `0.tmp`), `snap/db` | `exist(wal)=true`, `removeBackendDurably`, `Discard`, fresh | `VERDICT (on the stock-ext4 configuration: yes) create-K: PASS (fresh branch; final state equals a fresh start's)` |
| create-P0 | `member/wal.tmp` (the rename not committed), `snap/db` | `exist(wal)=false`, fresh | `VERDICT (on the stock-ext4 configuration: yes) create-P0: PASS (…)` |
| create-P1 | `member/wal` (the rename committed), `snap/db` | `exist(wal)=true`, `removeBackendDurably`, `Discard`, fresh | `VERDICT (on the stock-ext4 configuration: yes) create-P1: PASS (…)` |
| discard-K | `member/wal.tmp`, db absent | `exist(wal)=false`, fresh | `VERDICT (on the stock-ext4 configuration: yes) discard-K: PASS (…)` |
| discard-P0 | `member/wal` (the rename not committed), db absent (its removal committed before) | `exist(wal)=true`, `Discard`, fresh | `VERDICT (on the stock-ext4 configuration: yes) discard-P0: PASS (…)` |
| discard-P1 | `member/wal.tmp` (the rename committed), db absent | `exist(wal)=false`, fresh | `VERDICT (on the stock-ext4 configuration: yes) discard-P1: PASS (…)` |
| wn1 | `wal.tmp`, no `wal`, `db` with `key` 1 | `exist(wal)=false`, no removal, fresh | `VERDICT (on the stock-ext4 configuration: yes) wn1: COUNTEREXAMPLE REPRODUCED (Exist false, backend kept, Key bucket non-empty after a fresh-branch start)` |
| wt1 | `Unsaved` = `unexpected block type 0`; `ValidSnapshotEntries` = [(0,0) (5,0)] | WAL kept, restart branch, `panic: failed to recover v3 backend from snapshot`, exit 2 | `VERDICT (on the stock-ext4 configuration: yes) wt1: COUNTEREXAMPLE REPRODUCED (WAL kept, restart branch, RecoverSnapshotBackend error, Logger.Panic)` |

Every `create`/`discard` crash, kill or power loss, took the fresh branch and ended equal to a fresh
start's state (tree, WAL sha, every bucket): nothing contradicts the widening. The P0/P1 pairs saw
both sides of each window's rename (P0: the old name, P1: the new one), so both crash states of
case (C) were reached on the stock-ext4 configuration. The two counterexamples reproduce on the stock-ext4 configuration as in run 1. (The create-K
restart logged a `slow fdatasync`, 1.15 s: the host was running builds; no effect on the outcome.)
The loop devices and mounts were released by the script's `dropfs`; the images were deleted after.

## The stock-ext4 run's driver (kept for reruns)

`examples/osfs/semantics/walcrash/run-on-stock-ext4.sh WORKDIR` (no `NOLOOP`): needs sudo and loop devices; makes
one stock-ext4 filesystem per scenario with `mkfs-mount.sh`, checks it with `check.sh` (stops if not the stock-ext4 configuration), and runs
create-{K,P0,P1}, discard-{K,P0,P1}, wn1, wt1. P0 mounts `commit=300` and copies the image while the
process is stopped at the fsync (the rename uncommitted); P1 mounts `commit=1` and copies 3 s into the
stop (the rename committed); each copy is recovered by `stock_recover` and mounted before the restart. Each
scenario prints `VERDICT (on the stock-ext4 configuration: yes) …`. Run 2 above is its first run (the P paths exercised).

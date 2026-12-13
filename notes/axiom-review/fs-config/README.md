# The target stock-ext4 configuration of the Linux file extension

Configuration C was renamed stock-ext4 on 2026-12-13 (Upamanyu): Linux 7.0 with an ext4 file system
made and mounted with the stock defaults. Older text (GitHub threads, `notes/status-history.md`,
recorded outputs, whose `check.sh` printed "is C") says "configuration C", "on C" or "config-C";
the scripts were `c_mkfs`/`c_mount`/`c_check`/`c_recover` (now `stock_mkfs`, `stock_mount`,
`stock_check`, `stock_recover`), `run-models-on-c.sh` and `walcrash/run-on-c.sh` (now
`run-models-on-stock-ext4.sh`, `walcrash/run-on-stock-ext4.sh`), and the tests' directory variable
`SEMANTICS_C_DIR` (now `SEMANTICS_STOCK_EXT4_DIR`, the old name still read).

The Fs v2 semantics (`GooseLang/Ext/Fs/Impl.lean`, its header's "The stock-ext4 configuration") claims to
describe one machine configuration and nothing else. Every decision is checked against it, and
every experiment of `notes/axiom-review/` runs on it, made by `mkfs-mount.sh` and checked by
`check.sh`, so that a new test cannot land in a corner of a wider family no decision was
checked against (the flip-flops of rounds 1-4: `fs-v2-r4.md`).

| | stock-ext4 |
|---|---|
| Kernel | Linux 7.0 (any 7.0.* build, as `check.sh` checks), x86-64, 4 KiB pages, no swap. Builds measured: 7.0.0-38-generic (Ubuntu; the first rounds) and 7.0.0-1017-aws (Ubuntu's AWS build, the hosts fk-lean1/2: the crash-size runs of 2026-11-28/29, `fs-szcrash-evidence.md`, and the link runs, `fs-link/results.md`); each experiment names the build it ran on |
| Filesystem | one local ext4, `mkfs.ext4` defaults (e2fsprogs 1.47: 4 KiB blocks, extents, `has_journal`, `metadata_csum`, `orphan_file`; no `bigalloc`, `fast_commit`, `casefold`, `inline_data`) |
| Mount | ext4's default options: `data=ordered`, `delalloc`, `dioread_nolock`, barriers; any `commit=` interval; not `journal_async_commit`, `nobarrier`, `data=journal`/`writeback`, `nodelalloc`, `dioread_lock`, read-only |
| Process | `RLIMIT_FSIZE` unlimited; Go 1.27.3 (the pinned toolchain); every page of a `pwrite`'s source can be faulted in (no memory-cgroup OOM failing a kernel-mode fault: it gives `EFAULT` after progress, mid-page) and no allocation fails in the write path (an `ENOMEM` in `write_begin` after a short copy stops mid-page): both assumed, from the kernel source, for the page-cut rule (`GooseLang/Ext/Fs/Impl.lean`'s header) |
| Device | honours cache flushes, writes 512-byte sectors atomically, no media errors |

Why this configuration: it is a reasonable etcd deployment. etcd's hardware guide recommends
local SSD storage and needs no special mount option; ext4 made and mounted with its defaults is
the root filesystem of Ubuntu's and Debian's installers and of most cloud images. It is also this
machine's own root filesystem, so every claim can be measured here.

Outside the stock-ext4 configuration (xfs, `data=journal`, 1 KiB/2 KiB blocks, other kernels): not described. Adding one is a
change of the semantics' claim, with its own pass of the experiments below.

## The scripts

- `mkfs-mount.sh`: sourced; `stock_mkfs IMG` makes a 1 GiB sparse image with `mkfs.ext4`'s defaults
  on a loop device (1 GiB: mke2fs's "default" type, not "small"); `stock_mount DEV DIR [OPTS]` mounts
  it with the default options (`OPTS` may add `commit=N`, or a contrast such as `dioread_lock`,
  which the experiment then says); `stock_check DIR` runs `check.sh`.
- `check.sh MOUNT [--allow OPT]`: exits 1 unless the mount and this process are the stock-ext4 configuration (kernel, arch,
  page size, `ulimit -f`, swap, filesystem type, block size, features, the kernel's effective
  ext4 options from `/proc/fs/ext4/<dev>/options`).
- `crash.sh WORKDIR SCENARIO [OPTS]`: a crash with the journal's writes on disk and the data's
  held back by `dm-delay` (the interleaving where metadata committed before its data); scenarios
  `append-new`, `empty-write`, `append-end`, `keep-size`, `shrink-grow` (the outcome the crash
  rule allows is in the script's header).
- `trunc-size.sh WORKDIR [N]` (2026-11-25): `N` power losses (the device frozen by `dmsetup suspend
  --nolockfs`, copied, recovered by a mount) during a loop of `ftruncate`s of a synced file to
  non-page-aligned targets; exits 1 unless every recovered size is the synced size or a target
  (`examples/osfs/semantics/data_truncate_size_exact.go`). Result on the stock-ext4 configuration, 2026-11-25: 40 crashes, every
  size a target or 16384 (all 8 seen), exit 0. Again 2026-11-28 (200 crashes, all in the set; raw
  output `out/trunc-size-2026-11-28.txt`).
- `trunc-grow.sh WORKDIR grow|mixed|bolt [N]` (2026-11-28; `TRUNCGROW` names a build of
  `examples/osfs/semantics/truncgrow`): the same freezes during `DB.grow`-shaped page-aligned
  truncates (`grow`), a mix of appends, an in-place write and truncates (`mixed`, checked against
  `szCrash`'s set), or bbolt itself (`bolt`: aligned sizes, and bbolt opens and reads every crash
  image). Raw output in `out/`, counts in `notes/axiom-review/fs-szcrash-evidence.md`.

## Results on the stock-ext4 configuration (2026-11-09)

| scenario | crash image after recovery | the model |
|---|---|---|
| `append-new` (4096 zero bytes synced; `pwrite 07` at 4096) | size 4097, extent `Uninit`, byte 4096 = `00` | allowed: page 1 is durable zeros |
| the same, `dioread_lock` (not the stock-ext4 configuration) | size 4096 | allowed |
| `empty-write` (empty synced file; `pwrite 07` at 0) | size 1, byte 0 = `00` | allowed (`crash_new_block_zeros`) |
| `keep-size` (`fallocate -k 4096 4096` synced; `pwrite 07` at 4096) | size 4097, byte 4096 = `00` | allowed: KEEP_SIZE changes nothing |
| `shrink-grow` (8192 bytes synced; truncate 100, fsync, truncate 8192), data delay 20 s | size 100 | allowed |
| the same, data delay 1 s | size 8192, bytes from 100 on `00` | the guarantee (`crash_past_end_zeros`) |
| `append-end` (size 1, `00 07` on disk; `pwrite 05` at 2) | size 1 | allowed |

`fs-v2-f3/ordered.sh` (the stock-ext4 configuration's `mkfs` and mount, its own crash method: the image copied 3 s after the
change, periodic writeback off, `commit=1`) gave the unordered append into the end's block: size
2 reading `00 00`, and with `STALE=1` size 2 reading the stale `07` (`fs-v2.md`, F3).

## The #92 os-model change on the stock-ext4 configuration (2026-12-13)

The kernel claims of the os-model change of #92 (`osmodel-v5/2026-12-12`, merged into
`osmodel-int/2026-12-12` at `34b510d1575`), first measured off the stock-ext4 configuration, run on the stock-ext4 configuration: Linux 7.0.0-1014-aws
(Ubuntu's AWS build, x86-64), go1.27.3, `stock_mkfs` on a 1 GiB loop image and `stock_mount` with no
options, `check.sh` passing (exit 0) on both images. The tests are `examples/osfs/semantics`'s,
with `SEMANTICS_STOCK_EXT4_DIR` the mount (what `run-models-on-stock-ext4.sh` does; run by hand to keep the image in
the job's directory). Raw output: `out/osmodel-v5-stock-ext4-run-2026-12-13-image1-targeted.txt` (the
targeted tests) and `out/osmodel-v5-stock-ext4-run-2026-12-13-image2-full.txt` (the whole package, `-v`).

| claim | tests | on the stock-ext4 configuration |
|---|---|---|
| NamesFit: no name of more than 255 bytes in a tree of the stock-ext4 configuration (`env_names_fit_at_first_start.go`) | `TestNamesFitAtFirstStart` | PASS (both images) |
| RemoveAll's chunks: `Readdirnames(1024)` returns exactly 1024 names while 1024 are left, so a fresh fd's first read of a non-empty directory is not empty and a short chunk is the end; another pass only after a full chunk (`model_os_removeall.go`) | `TestReaddirChunksFreshFd` (added for this run), `TestRemoveAllChunkSizes`, `TestAtRemoveAllChunks`, `TestAtRemoveAllModel`, `TestPathTooLongRemoveAll` | PASS (image 2; image 1 all but `TestAtRemoveAllChunks`, below) |
| unlinkat/openat of an absent name (never read, or read then removed): `ENOENT`, nothing changed (the model: some errno, nothing changed) | `TestReaddirChunksFreshFd`, `TestRemoveAbsentOrDir` | PASS (both images) |
| `WriteEmpty`: a zero-byte `write(2)` is `(0, nil)` on a writable fd, `EBADF` on a read-only one, nothing changed (`model_os_writefile.go`) | `TestEmptyWrite` | PASS (both images) |

The whole package on image 2: every test passed but those that need root (`TestNoIoErrPerm*`,
`TestNoIoErrProtected*`, `TestPermOwner*`: skipped, not run as root; none is about this change).

`TestAtRemoveAllChunks` failed on image 1 (40 of 40 trials: `x` created after the last read,
`RemoveAll` failing with `ENOTEMPTY`, an outcome the model allows) because it requires one run
where `x` is removed before an old name, which needs `f0` in the first chunk, and `f0`'s place in
a directory's read order is fixed by the image's directory hash seed (ext4's htree order,
`half_md4` seeded by the superblock's hash seed, chosen at random by `mkfs`): on image 1 `f0` was
at 1926 of 2000, so in the last chunk in every trial. Image 2 (`f0` at 802) gave the run in 40 of
40 trials. No outcome seen on either image is outside the model.

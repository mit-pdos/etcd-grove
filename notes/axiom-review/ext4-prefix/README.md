# ext4: overlapping directory operations can become durable out of visibility order (measured, 2026-11-29)

**Why this is here.** It is the evidence for the crash rule over directory operations in `GooseLang/Ext/Fs/Tree.lean`
(`Follows`/`Closed`: a crash keeps a set of logged operations closed under "completed before it began", not a prefix
of the log). A simpler rule, "a crash keeps a prefix of the order operations became visible", was considered on
2026-11-29 (the original V4 design) and is **unsound on ext4**. `unlink`/`rename`/`rmdir` stop their jbd2 handle
before the VFS updates the dentry, so a create in another directory can become visible first, land in a later
transaction, and be lost while the earlier transaction (holding the unlink) commits. Kernel-source analysis:
`kernel-source.md`. Measured below with dm-log-writes (hits for unlink/rename/rmdir; 0 for the create/create,
same-directory and no-hog controls). This complements round 5's B1 (`../fs-v2-r5.md`), which checked that `Follows`
holds but not whether a prefix rule fails.

Kernel: 7.0.0-1014-aws (the stock-ext4 configuration otherwise, per `check.sh`). The scripts use the original run's work
directories; set your own before rerunning. Large raw traces are `xz`-compressed.

---

# ext4 measurement: can two overlapping dir ops become durable in the opposite order of their visibility?

Companion to `ext4-prefix-order.md` (source analysis). Run on 2026-11-29. Scripts and per-run outputs:
`ext4-prefix-measure/` (scripts) and `ext4-prefix-measure/results/`.
[M] = measured; [I] = inferred.

## Verdict

**[M] Yes, it happens, for B = unlink, rename and rmdir.** The order is: op A (a create in another directory)
becomes visible before op B, then a crash leaves B durable and A missing. Every such case comes from the mechanism
predicted in ext4-prefix-order.md. B's jbd2 handle stops, then B is preempted before `d_delete`/`d_move`. Meanwhile
the commit thread moves T1 to FLUSH, and A on another CPU starts its handle in T2, creates its file, and returns. A
`stat(b/y)` then still finds y. The crash image at T1's commit point has y gone and A's file absent.
- **[M] Controls had 0 hits:** create/create, the same-directory pair, and unlink without the hog.
- **[M] The general rule fails as well.** "Kept set = prefix (downward-closed set) of the observed visibility order"
  is broken in every image that has a hit. Those images are exactly the edge violations. There were 0 real-time-only
  violations: no image kept an op that began after a non-kept op had already returned.
- **[M] The closed-program oracle (coordinator's scenario) had 0 HITs** in 4 valid runs (oracle2-5). The oracle variant widened the window much less often (see
  below), so this is not evidence of absence. [I] Its panic condition is the same edge plus an fdatasync'd record.
  The fdatasync does not force a commit (measured, below). So a hit needs only an inversion round plus T2 committing
  after A's fdatasync flush, which the unlink runs show is reachable.

## Environment
- Kernel **7.0.0-1014-aws** (Ubuntu AWS build, PREEMPT_LAZY, HZ=1000). This is **not** the stock-ext4 configuration's
  7.0.0-38-generic. check.sh passes otherwise, and its kernel check only requires `7.0.*`. 16 CPUs, idle machine.
- Each run: fresh 1 GiB sparse image on a loop device, `mkfs.ext4 -q -F` defaults (4 KiB blocks, no fast_commit),
  then `dm-log-writes` over it, with the log on a second 1 GiB loop device. Mounted `-o commit=1`; otherwise ext4
  defaults (data=ordered, delalloc, dioread_nolock, barrier). `check.sh` (fs-config) confirmed the stock-ext4 configuration before every run
  (`runs/*/check.txt`).
- Safety: only files under `.../tmp/prefixm/`. Each run's loop devices are recorded in `runs/*/devs.txt` and detached
  on exit by a trap. At the end, `losetup -a` and `dmsetup ls` show no leftovers. Free space stayed at 73 GiB. Only
  `dm_log_writes` was loaded. One hog at a time, at most ~15 s of hog time per run. RT throttling stayed at its
  default (950000/1000000). No sysctls were changed.

## Method
- `pfx.c` runs the workload, starting at a log mark taken after all setup was synced.
  - Setup: dirs `b/`, `a0..a{N-1}/`; per round, `b/y_r` (an empty dir `b/d_r` for rmdir), each fsync'd; for the oracle,
    `rec` (zeros, written and fsync'd); then sync.
  - **B thread** (comm pfxB, pinned to CPU 15, SCHED_OTHER). For each round r it does
    `unlink(b/y_r)` | `rename(b/y_r, b/z_r)` | `rmdir(b/d_r)` | (control) `create(b/y_r)`. It then puts a mark `r<r>`
    in the log with the DM_TARGET_MSG ioctl.
  - **N A threads** (comm pfxA, any CPU except 15). Each loops `open(ai/x_r_k, O_CREAT|O_EXCL)`, close, then
    `stat(b target)`, every ~50 µs, until it sees that B has returned (at most KMAX=12 per round). It records the
    CLOCK_MONOTONIC times and whether the stat said "B not yet done". That observation is the edge A->B.
    - samedir control: the A threads create in `b/` itself.
    - oracle: if the stat says y is present, `pwrite(rec, "1", slot)` then `fdatasync(rec)`.
  - **syncfs thread:** `syncfs` every 3 ms.
- **Widening:** the jbd2 kthread of the test device (`jbd2/dm-0-8`) was pinned to CPU 15 with `chrt -f 2`. `hog.c` is
  a SCHED_FIFO prio-1 duty-cycle hog on CPU 15: busy 1000 µs / sleep 100 µs (oracle3/4: 500/50). Only CPU 15 was used.
- **Tracing** (`trace.bt`, bpftrace):
  - `jbd2:jbd2_handle_start` (tid, line) for pfxA/pfxB;
  - `jbd2_commit_flushing`;
  - kprobe `jbd2_journal_stop` and kretprobe `ext4_unlink/rmdir/rename2` -> kprobe `d_delete/d_move` on pfxB. This
    measures the window from B's handle stop to its dentry update.
  - for the oracle: `ext4_sync_file` and any `jbd2_log_start_commit / __jbd2_log_start_commit / jbd2_log_wait_commit /
    jbd2_complete_transaction / jbd2_journal_force_commit` called inside it.
- **Checking** (`replay.py`; the log parser is from fs-v2-r5 `meta/replay.py`):
  - The log is replayed onto a copy of the base image, stopping at **every FLUSH/FUA entry**.
  - At each stop, a throw-away non-persistent dm-snapshot of the image is made. It is recovered by a **kernel mount**
    (journal replay, as at boot), then listed.
  - Checks on each image:
    - (1) edge: for each observed A->B, B must not be done (y_r gone / z_r present / d_r gone) while ai/x_r_k is absent;
    - (2) prefix: the kept set must be downward-closed under the edges plus real time (op1 returned before op2 began);
    - (3) rename atomicity: exactly one of y_r and z_r exists;
    - (4) oracle: `rec[slot]=='1'` and x absent and y absent means HIT.
  - Separately, an online check from the trace: an edge A->B where A's create handle tid > B's dir-op handle tid.
    B's first handle in its interval is the dir-op handle (line 3252 for unlink). A later handle (inode.c:237,
    evict) belongs to the next transaction and is ignored.

## Results (all runs: N=4 A threads, KMAX=12, syncfs 3 ms, hog 1000:100 unless noted)

| run | B op | rounds | A creates | observed edges | B window >1 ms (max) | online tid inversions (rounds) | crash points | distinct images | points violating | edge-violations summed over points | real-time-only viol. |
|---|---|---|---|---|---|---|---|---|---|---|---|
| unlink1 | unlink | 1800 | 53136 | 44282 | 10 (1.52 ms) | 83 edges, 4 rounds | 633 | 301 | **8** | 166 | 0 |
| u1 (pilot; old window probe) | unlink | 1500 | 43783 | 36554 | n/a | (tid bug, see note) | 540 | 253 | **6** | 140 | 0 |
| rename1 | rename b/y->b/z | 1800 | 61255 | 54850 | 24 (1.54 ms) | 153 edges, 9 rounds | 634 | 300 | **18** | 306 | 0 (atomicity 0) |
| rmdir2 | rmdir b/d_r | 1200 | 51327 | 47664 | 14 (2.35 ms) | 110 edges, 6 rounds | 615 | 288 | **12** | 220 | 0 |
| **create2 (control)** | create b/y_r; edge = stat absent | 1200 | 45843 | 41776 | n/a (no d_delete) | 0 | 450 | 211 | 0 | 0 | 0 |
| **samedir2 (control)** | unlink; A in b/ | 1200 | 51496 | 46896 | 6 (1.49 ms) | 0 | 475 | 221 | 0 | 0 | 0 |
| **unlinknohog1 (control)** | unlink, no hog/pinning | 1800 | 23532 | 12433 | 0 (max 19 µs) | 0 | 220 | 100 | 0 | 0 | 0 |
| oracle2 | unlink + rec/fdatasync | 1200 | 9639 | 4165 | 4 (1.01 ms) | 0 | 5574 | 2499 | 0 HIT | 0 | 0 |
| oracle3 | same, N=6, hog 500:50 | 800 | 9833 | 3816 | 0 (517 µs; 7 >100 µs) | 0 | 4976 | 2621 | 0 HIT | 0 | 0 |
| oracle4 | same, N=6, hog 500:50 | 800 | 9694 | 3855 | 0 (545 µs; 6 >100 µs) | 0 | 4998 | 2622 | 0 HIT | 0 | 0 |
| oracle5 | same, N=8, hog 1000:100 | 600 | 9640 | 3621 | 2 (1.01 ms) | 0 | 4646 | 2637 | 0 HIT | 0 | 0 |

Notes:
- **Each inversion round produced exactly 2 violating crash points**, with identical contents: T1's commit FUA and the
  next flush before T2 commits. The violating rounds found by replay equal the rounds of the online tid inversions,
  in every run. For example, rename1: replay rounds 198, 614, 734, 944, 1051, 1062, 1221, 1358, 1391 = trace rounds.
- **Discarded runs:**
  - rmdir1, create1, samedir1: ENOSPC. R·N·KMAX was more than the 64k inodes of a 1 GiB fs, so they were rerun with
    R=1200.
  - oracle1: 57 "HITs" were a checker bug. The rec slot stride used the largest observed k instead of KMAX. This was
    fixed by having pfx print N/KMAX, and oracle1 was rerun as oracle2.
  - u1: its online tid check wrongly took B's evict handle (next tid). The image result (6 violating points) stands.
- **Edges in the controls:** the same-directory edges all formed before B took b's lock, so they are harmless. The
  6 widened windows there produced no inversion, because A's create in b/ waits for B's parent lock, which is held
  past d_delete. In create/create, B's d_instantiate comes before its handle stop, so there is no window at all.
  The trace shows no W events.

## One hit, exactly (unlink1, round 454) [M]
Times are µs relative to 1956139158000000 ns (CLOCK_MONOTONIC; bpftrace `nsecs` is on the same clock).
1. B: `unlink(b/y_454)` starts at −0.4 and returns at 1104.8. Its dir-op handle starts at **62.9 in tid 1887**
   (namei.c:3252). Its last `jbd2_journal_stop` is at about 70.6.
2. **T1887 enters T_FLUSH at 234.3** (`jbd2_commit_flushing`). B is not running: jbd2 and the hog have CPU 15.
3. A threads 0-3, create k=3, `ai/x_454_3`: the handles start at 274.1 / 278.4 / 278.4 / 275.6 in **tid 1888**. The
   creates return at about 646-649. Each next `stat(b/y_454)` finds **y present**. The same holds for k=4..8 (all in
   tid 1888, up to about 1053). k=0..2 were in tid 1887.
4. **B's `d_delete` runs at 1088.7, 1018 µs after its handle stop.** k=9 is the first create whose stat sees y gone.
5. Crash image at **log entry 6927** (T1887's commit; the next mark in the log is r457), and the same image again at
   entry 7037: **`b/y_454` absent; `a0..a3/x_454_3 .. x_454_8` absent** (`x_454_{0,1,2}` present), with 13221 ops
   kept. That is 24 observed edges ("ai/x_454_k visible before y_454 gone") violated in one image.
   Raw data: `results/unlink1.{ops,trace,detail}.txt`.

## Was the window widened? [M]
B window = B's last `jbd2_journal_stop` -> `d_delete`/`d_move`:
- Without the hog: median 1.3 µs, max 19.4 µs. There were 0 inversions in 1800 rounds.
- With the hog (1000:100): median about 1.5-2 µs. **10-24 rounds per run had a window over 1 ms** (max 2.35 ms), and
  4-9 of those became inversions. With hog 500:50, the window was at most ~0.55 ms and there were 0 inversions.
- The widening works as ext4-prefix-order.md predicted. B's journal_stop wakes the FIFO jbd2 thread on the same CPU,
  which preempts B before the VFS dentry update. While jbd2 waits on I/O, the hog runs and B stays off the CPU.

## Oracle scenario: does fdatasync(rec) force a commit? [M]
No. In oracle2/3/4/5 (and oracle1), `ext4_sync_file` from pfxA was called 4165 / 3816 / 3855 / 3621 times, and
`jbd2_complete_transaction` was called the same number of times. But **0 calls** to `jbd2_log_start_commit`,
`__jbd2_log_start_commit`, `jbd2_log_wait_commit` or `jbd2_journal_force_commit` were made inside it. The tid
`jbd2_complete_transaction` asks about is rec's `i_datasync_tid`, which was committed at setup, so it returns at once.
The overwrite is in place on already-allocated blocks. pwrite's mtime update goes through ext4_dirty_inode into the
running transaction, but fdatasync does not wait for it. [I] Caveat: if `__jbd2_log_start_commit` were inlined into
`jbd2_complete_transaction`, that kprobe could miss it. `jbd2_log_wait_commit` (exported) is not inlined, and it also
counted 0. A forced commit would have to be waited for, so no commit was forced.
- **Why the oracle runs did not hit [I]:** A threads spend most of their time in fdatasync (one device flush each, on
  loop on EBS). So there were 5x fewer A attempts, and fewer widened B windows (0-4 over 1 ms per run, against 10-24
  in the plain runs). No round had both. The panic condition needs an inversion round (shown reachable above). It
  also needs T2 to commit after A's fdatasync flush is logged, and the syncfs period (3 ms) is longer than A's
  stat+pwrite+flush. Both look reachable, but were not observed together.

## Scale / effort
- 11 valid runs plus 1 pilot (u1), and 4 discarded runs. About 15k B ops and about 330k A creates across the valid runs.
- About 28k crash points recovered by kernel mount, about 14k distinct images.
- Hog time was at most ~15 s per run, about 1h45 in total. Only CPU 15 was used.

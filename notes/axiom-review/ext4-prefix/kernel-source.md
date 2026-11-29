# ext4 (v7.0): can durability order invert visibility order across overlapping dir ops?

Source: linux-7.0 tarball from cdn.kernel.org (fs/ext4, fs/jbd2, fs/namei.c, fs/dcache.c,
include/linux/jbd2.h), extracted from the kernel.org linux-7.0 tarball.
[R] = read in source at the cited file:line. [I] = inferred.

## Verdict

**It is possible, but only for some pairs. The exact interleaving in the brief (B = create, A = create) is
IMPOSSIBLE.** It is possible when op B is one whose dentry change becomes visible *after* its jbd2 handle
has stopped: B in {unlink, rmdir, rename/exchange/whiteout}. A can be any op in a directory that B
does not lock.

### Why step 3 of the brief can't happen (create/mkdir/link/symlink/mknod as B)
- [R] jbd2/commit.c:440 sets `T_LOCKED`. :454 `jbd2_journal_wait_updates` waits for t_updates==0.
  :456 `T_SWITCH`. :532-535 `T_FLUSH`, `j_running_transaction = NULL`, then `wake_up_all(j_wait_transaction_locked)`.
- [R] jbd2/transaction.c:312 `start_this_handle` -> `add_transaction_credits`. At :220
  `if (t->t_state != T_RUNNING) { wait_transaction_locked(); return 1; }` -> goto repeat. A
  non-reserved handle never joins a LOCKED or SWITCH transaction. It also never gets a new one while the old one is
  still `j_running_transaction`. It sleeps until T_FLUSH (:138-153). Only reserved handles may join a T_LOCKED
  transaction (:410-424). ext4 uses reserved handles only for writeback. Dir ops start with rsv=0: [R] ialloc.c:1087
  `__ext4_journal_start_sb(..., nblocks, 0, ...)`, and `ext4_journal_start` is used in rmdir/unlink/rename.
- [R] For create/mkdir/link, visibility happens before the handle stops:
  ext4/namei.c:2787 `d_instantiate_new` (ext4_add_nondir) -> :2833 `ext4_journal_stop` (ext4_create);
  mkdir :3039 -> :3046; link :3474 -> :3480; mknod/symlink go through ext4_add_nondir.
- Therefore, if B (create) holds an open handle in T1 and T1 locks, A's `ext4_journal_start` blocks
  until B stops and T1 reaches T_FLUSH. vis(B) < stop(B) < T1 flush < start(A) < vis(A).
  So whenever A lands in a later transaction than B, B was already visible. **Create/create (or any pair where B
  becomes visible inside its handle) cannot invert.** [R+I]

### The pattern that does invert (B = unlink / rmdir / rename)
- [R] VFS changes the dentry only after the fs method returns, which is after `ext4_journal_stop`:
  - unlink: __ext4_unlink stop at ext4/namei.c:3286. Then namei.c vfs_unlink: inode_unlock(target), then
    `d_delete_notify` at :5491 (d_delete, dcache.c:2517).
  - rmdir: ext4_rmdir stop at ext4/namei.c:3215. Then vfs_rmdir shrink_dcache_parent, S_DEAD, inode_unlock,
    `d_delete_notify` at namei.c:5357.
  - rename: ext4_rename stop at ext4/namei.c:4028/4031. Then vfs_rename `d_move`/`d_exchange` at
    namei.c:6047/6049. ext4 does not set FS_RENAME_DOES_D_MOVE (super.c:7496).
- Until d_delete/d_move runs, b/y's dentry is still positive and hashed. A lock-free (rcu-walk) `stat("b/y")` succeeds
  and does not take b's i_rwsem. [R dcache/namei; I that the observer takes the fast path. It does when the dentry is cached.]
- Interleaving:
  1. B = unlink(b/y) starts its handle in T1, removes the entry, and calls `ext4_journal_stop` (t_updates may hit 0).
  2. The commit thread moves T1 through LOCKED, SWITCH and FLUSH. T2 becomes running.
  3. A = create(a/x) starts its handle in T2 and calls `d_instantiate_new`, so a/x is visible. Its create returns.
  4. The observer runs `stat(a/x)` (present) and `stat(b/y)` (still present: B has not run d_delete yet).
  5. B runs d_delete. T1 commits.
  6. Crash before T2 commits. b/y is durably gone and a/x is absent, although a/x was visible first.
  The window is from ext4_journal_stop to d_delete/d_move. It is microseconds unless B is preempted. [I]
- A can be any op whose visibility precedes B's d_delete/d_move. That includes another unlink/rename in an unrelated
  directory that happens to finish first.
- Fast commit (not a default mkfs feature) and `dirsync` are out of scope. `dirsync` would force synchronous commits.

### (2) Same-directory pairs: serialized, no inversion
- [R] Create/mkdir/mknod: `filename_create` -> `start_dirop` -> `__start_dirop` takes `inode_lock_nested(dir, I_MUTEX_PARENT)`
  (namei.c:2929). It is held until end_creating_path/end_dirop, after vfs_create/vfs_mkdir return. open(O_CREAT) takes
  `inode_lock(dir)` around lookup_open in open_last_lookups (~namei.c:4586).
- [R] Unlink/rmdir: filename_unlinkat/filename_rmdir use start_dirop ... `end_dirop` (namei.c:5549 / :5402). d_delete
  runs inside vfs_unlink/vfs_rmdir, so it is under the parent lock.
- So for op1 then op2 in the same directory: start1 < vis1 < unlock1 < lock2 < start2, and tid(op1) <= tid(op2).
  Transaction ids are monotone in handle-start time, because start_this_handle joins only the current running
  transaction, and a later one if blocked. **Confirmed.** Slow-path lookups/readdir take `inode_lock_shared(dir)`
  (namei.c ~1945), so they cannot see a half-done op either.

### (3) Cross-directory rename
- [R] `__start_renaming` -> `lock_rename` (namei.c:3858/3759): s_vfs_rename_mutex plus both parents' i_rwsem
  (:3732-3748). It is held until `end_renaming` -> unlock_rename (:4100), after vfs_rename's d_move (:6047).
  s_vfs_rename_mutex serializes only cross-directory renames against each other.
- So a rename vs. any op in old_dir or new_dir is serialized, like a same-directory pair. **No inversion.**
- A rename vs. an op in a third directory C is unordered. Rename-as-B inverts by the mechanism above, because d_move
  comes after the handle stops.

## Coordinator addendum (1): "result-dependency implies safe" argument
**Verified, with no exception found in the dir-op methods I read.** Argument: B's result depends on A only through a
lookup or path walk. That lookup sees A only after vis(A). For every op type, start(A) < vis(A). The lookup happens
before start(B). So start(A) < start(B), and since tids are monotone in start time, tid(A) <= tid(B).
- The VFS checks run before the method: lookup_one_qstr_excl in __start_dirop (:2930); lookup_open (O_EXCL);
  rename target lookups in __start_renaming; IS_DEADDIR checks; the vfs_link i_nlink==0 check under the source inode lock.
- [R] ext4 checks that come after the handle starts:
  - ext4_rename `ext4_empty_dir(new.inode)` at ext4/namei.c:3890 runs after the handle start at :3871. Emptiness depends
    on child ops in the target directory. But vfs_rename holds the target directory's i_rwsem across ->rename
    (namei.c:5984-5992, lock_new_subdir is true for non-exchange). Child ops hold that same lock through their
    visibility. So this is still safe.
  - add_dirent_to_buf -EEXIST (:2053) and EXT4_DIR_LINK_MAX/EMLINK depend only on the same directory, which is locked.
  - ext4_rmdir checks ext4_empty_dir (:3163) before its handle, under the victim directory's lock taken in vfs_rmdir.
- [I] Resource dependency (ENOSPC/inode reuse): freed blocks and inodes are not reused until the freeing transaction
  commits. That is mballoc freed-data handling and ialloc's `recently_deleted`. `ext4_should_retry_alloc` forces a
  commit. So a create that succeeds because of A's frees has A's transaction committed or ordered first. I did not
  read mballoc in detail.
- Where the argument does NOT cover: an "anti-dependency", meaning an observation that B has *not yet* happened
  (stat(b/y) present). That is exactly the inverting case above, and it needs B in {unlink, rmdir, rename}.

## Coordinator addendum (2) + (4): measurement design
**The proposed pattern (thread 2 = create b/y, thread 1 = create a/x then stat b/y absent) cannot produce a violation.**
See "Why step 3 can't happen". It is still useful as a negative control: expect 0 hits. To find a violation, B must be
unlink/rmdir/rename, and the observation must be "B not yet visible" = *present* for unlink.

Setup: a single ext4 filesystem (default mkfs) on dm-log-writes over a scratch disk, a separate log device,
mount `-o commit=1`. Disable fast_commit explicitly (default mkfs has none).

Workload (per round r, fresh names):
- Dirs b/ and a1..aN/. There are N "A" threads, each in its own directory so a-side ops don't serialize on one i_rwsem.
  The b/y_r files are pre-created and fsync'd (plus sync) before the round.
- B thread: `unlink("b/y_r")` (variants: rename b/y_r -> b/z_r, or rmdir b/d_r). It logs t_ret after it returns.
- A thread i: `create("ai/x_r")` (O_CREAT|O_EXCL, close). It then immediately runs `stat("b/y_r")` and logs
  (seq, a-done, y_r present?). Use a global atomic counter for seq. Any later `stat("b/y_r")==present` after a
  returned create of ai/x_r gives the edge vis(A) < vis(B).
- Trigger commits densely. Besides commit=1, a helper thread calls `syncfs()` on another fd every ~1-5 ms. This raises
  the chance that a commit is LOCKED while B's handle is open, so A threads wait in wait_transaction_locked and get
  woken at T_FLUSH (commit.c:535) right after B's stop.

Widening B's window (stop -> d_delete). It is a few microseconds of straight-line code in vfs_unlink, so preemption
is the lever:
- Pin the B thread to CPU k (SCHED_OTHER, nice 19 or SCHED_IDLE).
- Pin the jbd2 kthread (`jbd2/<dev>-8`) to CPU k with `chrt -f -p 2`. When B's `jbd2_journal_stop` drops t_updates to 0,
  it wakes the commit thread (j_wait_updates), which preempts B immediately at the best point.
- Put a SCHED_FIFO prio-1 duty-cycle hog on CPU k (busy ~5 ms, sleep ~0.5 ms; set `kernel.sched_rt_runtime_us=-1`
  or keep the duty within budget). When jbd2 sleeps on I/O, the hog runs instead of B, so B stays stuck before
  d_delete for milliseconds. Meanwhile, A threads on other CPUs are woken at T_FLUSH, join T2, create, and stat.
- Optional (custom kernel): an `msleep` gated by a debugfs knob after `i_op->unlink` in vfs_unlink, or a fault-injection
  point. This makes the window deterministic. Kprobes/BPF cannot sleep there.
- Option: dm-delay under log-writes to slow the T1 commit block, keeping T2 open longer before its commit.

Checking images:
- Use xfstests `replay-log`: `replay-log --log LOG --replay REPLAYDEV --check fua --fsck ./check.sh`, or iterate over
  marks. Each jbd2 commit ends with a PREFLUSH|FUA commit block, so FUA points are the candidate crash states.
  In check.sh, snapshot first (dm-snapshot or copy to a file), because mounting replays the journal and writes.
  Then mount (journal recovery), list a*/x_* and b/y_*, unmount, and run `e2fsck -fn` as a sanity check.
- Property: let O be the set of logged ops with edges from observations: (create ai/x_r returned, then stat b/y_r present)
  gives A -> B. Add program order per thread, plus "op returned before another op started" if you want a real-time
  bound. An image fails if it contains B's effect (b/y_r absent) without A's effect (ai/x_r absent) for some edge
  A -> B. In general, the kept set must be downward-closed under the observed visibility edges, i.e. a prefix of some
  linear extension.
- Expected: 0 hits for create/create and for same-directory pairs (controls). Nonzero hits are possible for
  B = unlink/rename/rmdir with a cross-directory A. Report counts per configuration.
- Cheaper online pre-check without crashes: trace `jbd2:jbd2_handle_start` (has tid, type, line) and `ext4_unlink_exit`,
  plus kprobe `d_delete`, and log tids. A hit needs tid(A) > tid(B) together with A's observation of B not done.
  That shows the interleaving occurs before spending the effort on images.

## Not read / caveats
- include/linux/fsnotify.h was not extracted. I assume `d_delete_notify` calls d_delete. Either way it runs after the
  handle stop.
- ext4 fast_commit, data=journal, and casefold (d_invalidate inside the method, under the handle) were not analyzed.
  None is default.
- The mballoc/inode reuse claims in addendum (1) are inferred, not read.

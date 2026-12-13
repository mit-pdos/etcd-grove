# fs-newname: a new file's fsync commits its name, measured on the stock-ext4 configuration (2026-12-04)

The claim behind the Linux file extension's `Fsync` (`GooseLang/Ext/Fs/Impl.lean`, `commitCreated`;
`examples/osfs/semantics/meta_file_fsync.go`): a successful `fsync` or `fdatasync` of a regular file
created since the boot makes its creation (its name, in the directory it was created in) durable,
with every metadata operation that took effect before the create's call began, and no directory
`fsync`. **No contradiction**: after the returned sync, the new name was there with every byte at
every crash point of every run; without a sync (the control) it was there at none before the unmount.

**Host.** an AWS x86_64 machine, kernel `7.0.0-1014-aws`, go1.27.3. `check.sh` on every
filesystem: "is C (kernel 7.0.0-1014-aws, ext4, block size 4096, options rw, ..., dioread_nolock,
nodiscard, delalloc, journal_checksum, barrier, auto_da_alloc, ..., commit=60, ..., data=ordered,
...)". `commit=60` (the stock-ext4 configuration allows any `commit=` interval) so that no periodic commit lands the create's
transaction before the sync does. Filesystems made by `fs-config/mkfs-mount.sh` on loop devices
(1 GiB images, `mkfs.ext4` defaults).

**Method** (`newname.sh WORKDIR SCENARIO`, fs-link's and round 5's B1 method): the scenario runs
under dm-log-writes with a mark after each returned call (and before the unmount, `umount`);
`nreplay.py` replays the log onto the base image, stops at every flush/FUA entry, recovers the image
by a kernel mount (journal replay, as a boot) and lists the tree. Scenarios (`newnameops.go`, 200 ms
between calls): `fsync` (create `f`, write 64 KiB, `File.Sync`), `fdatasync` (the same with
`syscall.Fdatasync`, bbolt's sync), `empty` (create `f`, `File.Sync`, nothing written),
`empty-fdatasync` (create `f`, `syscall.Fdatasync`, nothing written: no data or size change, so only
the creation's `i_datasync_tid` makes `fdatasync` commit anything; added 2026-12-04 after the
independent review, `../fs-fsync-newname-review.md`, caveat 1), `newdir`
(`mkdir d`, create `d/f`, write, `File.Sync`: neither directory synced), `nosync` (create, write, no
sync: the control).

**Results** (5 runs per scenario, 2026-12-04; crash points 12-17 per run; 0 violations of the check:
after the mark of the returned sync, the name with all its bytes; never other names, never `d/f`
without `d`, never bytes other than the data's or zeros):

| scenario | before the sync's flush | the sync's own flush (before its mark) | after the sync returned, up to the unmount |
|---|---|---|---|
| `fsync` | empty (5/5) | `f` with the 64 KiB (5/5) | `f` with the data (every point) |
| `fdatasync` | empty (5/5) | `f` with the 64 KiB (5/5) | `f` with the data (every point) |
| `empty` | empty (5/5) | `f`, 0 bytes (5/5) | `f`, 0 bytes (every point) |
| `empty-fdatasync` | empty (5/5) | `f`, 0 bytes (5/5) | `f`, 0 bytes (every point) |
| `newdir` | empty (5/5) | `d` and `d/f` with the data (5/5) | both (every point) |
| `nosync` | empty at every point before the unmount (5/5) | - | the name appears only at the unmount's commit |

In the four synced scenarios the image moves from "no `f`" to "`f` with its data" at the flush the
sync issues itself (the journal commit of the transaction holding the create), before the sync
returns; `newdir`'s `mkdir` comes with it (it took effect before the create's call began: the model's
`Follows`). The control shows that nothing else commits the create in that window: the name is
absent at every crash point until the unmount commits the journal (where ext4 may also show the size
before the data, 65536 zero bytes, which the crash rule allows: an unsynced extension's candidates
are zeros and the data).

**Why** (Linux 7.0 source, `fs/ext4`): `ext4_sync_file` → `ext4_fsync_journal`, which for a regular
file waits for the commit of `commit_tid = datasync ? ei->i_datasync_tid : ei->i_sync_tid`
(`ext4_fc_commit` → `jbd2_complete_transaction`, `fast_commit` being off on the stock-ext4 configuration); `__ext4_new_inode`
sets both to the creating handle's transaction (`ext4_update_inode_fsync_trans(handle, inode, 1)`,
`ialloc.c`), the transaction in which `ext4_create` also adds the directory entry
(`ext4_add_nondir`, same handle), and later updates only raise them; jbd2 commits transactions in
order. So the sync's commit includes the create and every transaction before it, which holds every
metadata operation that returned before the create began (round 5, B1).

**Limits**: as fs-link's (the replay takes writes in completion order and cuts only at flushes/FUA;
recovery is the kernel's mount, not `e2fsck`). Measured for files created by `open(O_CREAT)` and
synced through the fd that created them, one thread (ext4's rule is per inode, so the model takes any fd of the file); the model's claim is no wider (the creation entry of the
synced inode; nothing for a later rename or removal, or for another file's creation).

**Raw output kept**: `raw/runs-2026-12-04-a.log` (the 25 runs of `fsync`, `fdatasync`, `empty`,
`newdir`, `nosync`: `check.sh`'s line, every distinct image with the entry and mark it was first seen
after, and the crash points by mark) and `raw/runs-2026-12-04-empty-fdatasync.log` (the 5
`empty-fdatasync` runs), as `newname.sh` printed them. The logs and images themselves are not kept
(1 GiB images, 2 GiB logs per run).

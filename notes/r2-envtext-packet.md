# IoCovers before/after (R2 option (a); helpers H51, H52, H54; branch i88w-r2fs/2026-12-06)

to: coordinator-E (for Upamanyu and Frans), as asked in #88 7465351759. Held: nothing here lands until they OK it.

## What changes in the environment assumption `NoIoErr` (GooseLang/Ext/Fs/Assumptions.lean)

The new operations are calls on a directory fd naming an entry: `unlinkat(fd, b, 0)` (`Unlinkat`),
`unlinkat(fd, b, AT_REMOVEDIR)` (`Rmdirat`), `openat(fd, b, O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC)`
(`Openat`). `NoIoErr` covers them as it covers the other calls on a directory fd (`DirSync`,
`DirClose`, `DirReadNext`): on an fd of a covered directory, by inode (`S.ino st df.ino`), and only
on a name that fits (`PathFits b`: at most 255 bytes). Where the semantics has a success, a covered
call has errno 0; where it has none, `PathErrno` fixes Linux's errno in two cases (measured on the stock-ext4 configuration,
`examples/osfs/semantics/meta_at_calls_test.go`): `EISDIR` for `unlinkat` without `AT_REMOVEDIR` of a
directory, `ENOTEMPTY` for `unlinkat(AT_REMOVEDIR)` of a non-empty directory.

Why it is needed: `os.RemoveAll.specSubS` concludes `err = nil → FsNoErrAt (child d b) → FsNoErrAt d →
b gone`. Every nil exit of the model below the top entry is now an `*at` call (an `unlinkat` answering
0/`ENOENT`, an `openat` answering `ENOENT`, an `unlinkat(AT_REMOVEDIR)` answering 0/`ENOENT`); without
covering them, an `ENOENT` failure of `unlinkat` on a directory or of `openat` on an existing one
would let RemoveAll return nil with `b` present, and the conclusion would be unprovable.
`FsNoErrOn Ps` already requires every inode covered (`∀ st i, Sio.ino st i`), so under it the new calls
are covered on every directory: no new path set is needed by the specs.

What it newly excludes (on covered directories, names that fit): a failing `unlinkat` of a file entry,
`unlinkat(AT_REMOVEDIR)` of an empty directory entry, `openat` of a directory entry (`EIO`, `ENOMEM`,
`EINTR`, `EMFILE` …, the same environment failures already excluded for `unlink`/`rmdir`/`open`), and
any errno other than `EISDIR`/`ENOTEMPTY` in the two `PathErrno` cases. Not excluded: anything on a
name of 256 bytes or more (`ENAMETOOLONG`), anything on an fd of an uncovered directory.

## The packet held for Upamanyu and Frans: FIVE held items (each its own commit; contrasts measured on the stock-ext4 configuration unless said)

1. **`IoCovers`/`ErrnoZero`/`PathErrno` cover the `*at` calls** (`e380eef469`, H51; C2 docstring
   `f6af2e566b`; branch `i88w-r2fs/2026-12-06`). Contrast: `meta_at_calls_test.go` `TestAtCalls`
   (Linux's `EISDIR` for `unlinkat(fd, dir, 0)`, `ENOTEMPTY` for `unlinkat(AT_REMOVEDIR)` of a non-empty
   directory, an entry removed through its directory's fd when its path is too long), `TestAtRemoveAllModel`:
   PASS (raw: `notes/axiom-review/fs-r2-pathfits/`). The failures it excludes (`EIO`, `ENOMEM`, ...) are
   assumed, as for `unlink`/`rmdir`/`open`.
2. **umask** (`3a23e36176`, branch `i88w-permenv/2026-12-06`): the process umask has no owner bits.
   Contrast: `meta_perm_owner_test.go` `TestPermOwnerUmask` (under umask `0o400` a `mkdir(0o700)` is
   unreadable and the later walk/open fails with `EACCES`).
3. **default ACLs** (`a60a09e532`, `i88w-permenv/2026-12-06`): no covered directory has a default ACL
   whose `user::` entry lacks rwx. Contrast: `TestPermOwnerDefaultACL` (a default ACL `user::r-x` makes
   the program's own `0600`/`0700` creations unwritable; without one, both succeed).
4. **readable directories** (F2: `e92fdf5473`, sharpened `1824e3e71b` after re-review R1; `i88w-r2fs`):
   search, read and write every directory of the roots' trees. Contrast: `TestNoIoErrPermDirRead` (as
   nobody: a subdirectory of mode `0o300` makes `os.RemoveAll` fail with `EACCES`; control `0o700`: nil,
   gone). The boot-tree argument needs items 2 and 3: **items 2-4 land together.**
5. **`Openat` in `MapLockCovers`/`MapLockOk`, exactly as `Open`** (`aab2e971ac`, H54; coordinator-E's
   OK, #88 7464058068; `i88w-r2fs`): an `openat` of a directory under an fd of a covered directory, from a
   state with **no free fd** (all `2^63` model fds taken), ends with errno 0 or `EINTR` (retried by
   `modelOpenDirAtLoop`), never `ENOENT`/`EMFILE`. Needed for `specSubS`'s `nil` exit "openat answers
   `ENOENT`" (`openat_noErr`, `GooseLang/Ext/Fs/TreeSharedAt.lean`). **No measurable contrast**: the clause
   speaks only of the model's own fd exhaustion, which no execution reaches (`2^63` opens without a
   close, beyond `receiptBound`); Linux's `EMFILE` at `RLIMIT_NOFILE` on `openat` (which takes its fd as
   `open` does, `get_unused_fd_flags` in `do_sys_openat2`) is the C1 fd-limit clause's (`e92fdf5473`:
   "at every `open` and `openat` ... fewer fds than `RLIMIT_NOFILE`"), whose contrast is
   `TestNoIoErrEmfile` (for `open`). Example text: `assumption_no_map_lock_err.go` (an `openat` loop, its
   panic excluded under the premise), `doc.go` row.

C1 (fd limits name `open` and `openat`, and bound RemoveAll's depth: `e92fdf5473`, `1824e3e71b`) rides
with item 4's commit.

Not assumption text, but trusted (decided by coordinator-E, 7463132803): the model change F1
(`101c4af339`: each pass of `os.RemoveAll`'s model reads in chunks, any prefix of what is left;
fresh non-author re-review sound, F1 resolved, `notes/axiom-review/fs-r2-pathfits.md`, `f3cf184de7`).

### Held text of items 2-3 (git diff 101c4af339 1824e3e71b, the trusted files)

```diff
diff --git a/GooseLang/Ext/Fs/Assumptions.lean b/GooseLang/Ext/Fs/Assumptions.lean
index ef6e7d9b7a..b919d20433 100644
--- a/GooseLang/Ext/Fs/Assumptions.lean
+++ b/GooseLang/Ext/Fs/Assumptions.lean
@@ -156,7 +156,10 @@ state with a free fd, the result fd `-1`); `EISDIR` for an `unlink` of a directo
 `rmdir` of a directory with an entry; and the same two of the calls relative to a directory fd
 (2026-12-06, #88, pending review): `EISDIR` for an `unlinkat` without `AT_REMOVEDIR` of a name holding
 a directory, `ENOTEMPTY` for an `unlinkat` with it of a name holding a directory with an entry
-(`examples/osfs/semantics/meta_at_calls.go`, measured). Nothing for any other case or call (an `open` with no free fd
+(`examples/osfs/semantics/meta_at_calls.go`, measured; no `ENOENT` case for them: a covered `unlinkat` of
+an absent name may fail with any errno; `os.RemoveAll`'s model takes an `ENOENT` for success, which a
+covered `unlinkat` then gives only for an absent name: a present file's succeeds, a directory's gives
+`EISDIR`). Nothing for any other case or call (an `open` with no free fd
 included: Linux takes the fd first, `EMFILE`, and `NoMapLockErr` speaks of it). Each case is one
 where the semantics has no success (`Impl.lean`: `Unlink` succeeds only on a file, `Rmdir` only on an
 empty directory, both only where the entry exists; `Open` without `O_CREAT` only where the path
@@ -226,15 +229,19 @@ no signal interrupts these calls; and no other process locks or unlocks them, th
 already takes the roots' files to be the process's own, `examples/osfs/semantics/locks_ofd.go`)
 (`examples/osfs/semantics/assumption_no_io_err.go`). **Permissions** (the stock-ext4 configuration's environment,
 `Impl.lean`'s "Environment"; 2026-11-19, the user's approvals via etcd-grove-03): the process may search
-every ancestor of a root and search and write every covered directory, and read and write every covered
-file (no `EACCES`, on the walk or on an `open` for writing), no covered directory's sticky bit denies a
+every ancestor of a root and search, read and write every covered directory, and read and write every
+covered file (no `EACCES`, on the walk, on an `open` for writing, or on an `open`/`openat` of a directory,
+which needs read; the read added 2026-12-06, #88 R2, finding F2 of
+`notes/axiom-review/fs-r2-pathfits.md`, held for Upamanyu's and Frans's review: a statement about the
+tree at boot, the program's own `mkdir`s granting their owner read, write and search under the umask
+clause held with it, branch `i88w-permenv`), no covered directory's sticky bit denies a
 removal or rename, no covered file or directory has the immutable or append-only attribute, the sysctls
 `fs.protected_symlinks` and `fs.protected_regular` deny nothing, an idmapped mount (if any) maps the
 process's fsuid and fsgid (no `EOVERFLOW` from `may_create`), and no Linux security module, seccomp
 filter or fanotify permission event denies or fails a call on them (no `EPERM`/`EACCES` from
 `may_delete`, `may_create`, `inode_permission` or an LSM hook; no `SECCOMP_RET_ERRNO`; no `FAN_DENY`);
 measured as contrasts in `assumption_no_io_err_test.go` (`TestNoIoErrPermissions`, `TestNoIoErrPermAncestor`,
-`TestNoIoErrPermFileWrite`, `TestNoIoErrProtectedSymlinks`, `TestNoIoErrProtectedRegular`). The clause is
+`TestNoIoErrPermFileWrite`, `TestNoIoErrPermDirRead`, `TestNoIoErrProtectedSymlinks`, `TestNoIoErrProtectedRegular`). The clause is
 stated for covered files and directories whose modes grant the owner that access (read and write; read,
 write and search), which the program's own calls cannot undo: the trusted models are stuck on an
 `O_CREAT` open whose `perm` lacks owner read or write and on a `mkdir` whose mode lacks owner read, write
@@ -242,7 +249,8 @@ or search (`models/os/model.go`'s `modelCreatePerm`, `models/syscall/model.go`'s
 2026-12-06), and no translated code can `chmod` (`examples/osfs/semantics/meta_perm_owner.go`: measured as
 a non-root user, such modes give `EACCES` on the later `open` or walk).
 **Fds and locks** (the stock-ext4 configuration's environment too; 2026-11-19, the user's decisions on the attack's
-findings F2' and F1'): at every `open` the process holds fewer fds than its `RLIMIT_NOFILE` soft limit
+findings F2' and F1'): at every `open` and `openat` (`os.RemoveAll` holding one fd per directory level,
+this bounds the depth of the trees it removes) the process holds fewer fds than its `RLIMIT_NOFILE` soft limit
 and the system's open files are below `fs.file-max` (no `EMFILE`/`ENFILE`; measured as a contrast:
 `TestNoIoErrEmfile`); and no fd is closed while a lock call on it is in flight
 (`env_no_close_during_lock.go`).
diff --git a/GooseLang/Ext/Fs/Impl.lean b/GooseLang/Ext/Fs/Impl.lean
index 1a2fa2674d..4a7823300d 100644
--- a/GooseLang/Ext/Fs/Impl.lean
+++ b/GooseLang/Ext/Fs/Impl.lean
@@ -37,15 +37,24 @@ lock command on that fd, made by another of its threads, has not returned (on Li
 own reference to the description, `fdget`, so it may take its lock, and succeed, after the `close`
 returned: a run the model's one-step `Flock`/`OfdLock`, which needs the fd open, excludes; the WAL and
 bbolt never close a file while locking it; 2026-11-19, the user's decision on the attack's finding F1';
-`examples/osfs/semantics/env_no_close_during_lock.go`). **Fds within the limits**: at every `open(2)`
+`examples/osfs/semantics/env_no_close_during_lock.go`). **Fds within the limits**: at every `open(2)` and `openat(2)` (`os.RemoveAll` holds one fd per
+directory level below its target, so this also bounds the depth of the trees it removes)
 the process holds fewer fds than its `RLIMIT_NOFILE` soft limit (which Go raises at start, `syscall`'s
 `init`), and the system's open files are below `fs.file-max` (so `open` gives no `EMFILE`/`ENFILE`: the
 model always has a free fd, `FdFree`, so `NoIoErr` lets no covered `open` fail on it; 2026-11-19, the
 user's decision on the attack's finding F2'; `env_config.go`, measured: `TestNoIoErrEmfile`).
 **Permissions**: the process
-may search every ancestor of every root, search and write every directory of the roots' trees, and read
-and write every file in them (no `EACCES` from `inode_permission`, on the walk or on an `open` for
-writing); no directory's sticky bit denies a removal or a rename in it; no entry has the immutable or
+may search every ancestor of every root, search, read and write every directory of the roots' trees, and
+read and write every file in them (no `EACCES` from `inode_permission`, on the walk, on an `open` for
+writing, or on an `open`/`openat` of a directory, which needs read: `os.RemoveAll`'s model opens every
+directory below its target; 2026-12-06, #88 R2, finding F2 of `notes/axiom-review/fs-r2-pathfits.md`,
+coordinator-E's decision, **held for Upamanyu's and Frans's review**; measured contrast as a non-root
+user: a directory of mode `0o300` makes `os.RemoveAll` fail with `EACCES`, `TestNoIoErrPermDirRead`;
+this is a statement about the tree at boot, since the program's own `mkdir`s grant their owner read,
+write and search: the models are stuck on a mode that does not, `meta_perm_owner.go`, and the
+process's umask has no owner bits, the umask clause held with this text on branch `i88w-permenv`,
+without which a `mkdir(0o700)` under umask `0o400` makes a directory the process may not read,
+review R1); no directory's sticky bit denies a removal or a rename in it; no entry has the immutable or
 append-only attribute; the sysctls `fs.protected_symlinks` and `fs.protected_regular` deny nothing (a
 symlink named as a call's last component in a sticky world-writable directory, such as a root's ancestor
 that `Open`'s outside case opens; an `O_CREAT` open of a file in one); if the
diff --git a/examples/osfs/semantics/env_config.go b/examples/osfs/semantics/env_config.go
index 0c17704051..744b468105 100644
--- a/examples/osfs/semantics/env_config.go
+++ b/examples/osfs/semantics/env_config.go
@@ -42,7 +42,9 @@ import (
 //   - no fd is closed while a lock call on it is in flight (2026-11-19, the
 //     user's decision on the attack's finding F1'): env_no_close_during_lock.go.
 //   - fds within the limits (2026-11-19, the user's decision on the attack's
-//     finding F2'): at every open(2) the process holds fewer fds than its
+//     finding F2'): at every open(2) and openat(2) (os.RemoveAll holds one
+//     fd per directory level below its target, so this also bounds the
+//     depth of the trees it removes) the process holds fewer fds than its
 //     RLIMIT_NOFILE soft limit (which Go's syscall init raises) and the
 //     system's open files are below fs.file-max, so open gives no EMFILE or
 //     ENFILE. The model always has a free fd (FdFree is unbounded), so
@@ -54,9 +56,19 @@ import (
 //     clause is the deployment's (a limit above what its clients need).
 //   - permissions (2026-11-19, the user's approvals via etcd-grove-03, after
 //     the attack A2 on PathErrno and the attack on its fix): the process may
-//     search every ancestor of every root, search and write every directory
-//     of the roots' trees, and read and write every file in them (no EACCES
-//     from inode_permission on the walk, nor on an open for writing); no
+//     search every ancestor of every root, search, read and write every
+//     directory of the roots' trees, and read and write every file in them
+//     (no EACCES from inode_permission on the walk, on an open for writing,
+//     nor on an open or openat of a directory, which needs read: os.RemoveAll
+//     opens every directory below its target; the read added 2026-12-06,
+//     #88 R2, finding F2 of notes/axiom-review/fs-r2-pathfits.md,
+//     coordinator-E's decision, held for Upamanyu's and Frans's review; a
+//     statement about the tree at boot: the program's own mkdirs grant their
+//     owner read, write and search, meta_perm_owner.go, given the umask
+//     clause held with this text on branch i88w-permenv (review R1: under
+//     umask 0o400 a mkdir(0o700) is not readable); contrast measured as
+//     nobody: TestNoIoErrPermDirRead, a 0o300 directory makes RemoveAll fail
+//     with EACCES); no
 //     directory's sticky bit denies a removal or rename in it; no entry has
 //     the immutable or append-only attribute; the sysctls
 //     fs.protected_symlinks and fs.protected_regular deny nothing (a
@@ -71,7 +83,7 @@ import (
 //     names come from the lookup, not from a check that precedes it, and a
 //     call NoIoErr lets succeed is refused by none of these
 //     (assumption_no_io_err.go; contrasts measured: TestNoIoErrPermissions,
-//     TestNoIoErrPermAncestor, TestNoIoErrPermFileWrite,
+//     TestNoIoErrPermAncestor, TestNoIoErrPermFileWrite, TestNoIoErrPermDirRead,
 //     TestNoIoErrProtectedSymlinks, TestNoIoErrProtectedRegular; the
 //     idmapped mount, seccomp and fanotify: from the kernel source
 //     (fs/namei.c may_create's fsuidgid_has_mapping; kernel/seccomp.c;
```

### Item 1 (H51, unchanged)


```diff
diff --git a/GooseLang/Ext/Fs/Assumptions.lean b/GooseLang/Ext/Fs/Assumptions.lean
index 4a41f7ca2d..b121b9bb94 100644
--- a/GooseLang/Ext/Fs/Assumptions.lean
+++ b/GooseLang/Ext/Fs/Assumptions.lean
@@ -96,7 +96,10 @@ are covered on an fd of a covered inode (since 2026-11-19), a lock call only whe
 (`LockStep`, `locks_spurious_eagain.go`); a covered blocking one ends with errno 0 or waits (its wait, a
 step since 2026-11-20, counts as `ErrnoZero`: the user's approval of option (A)). `flock` is not covered here: `NoMapLockErr` covers it (in the
 same form, its non-blocking `EAGAIN` allowed; the user's decision of 2026-11-20: one assumption per call, but for an `open` with no free fd, which both may name, `noIoErr_noMapLockErr_keeps`). A path call is covered only on
-paths that fit (`PathFits`, each of `rename`'s two). -/
+paths that fit (`PathFits`, each of `rename`'s two). The calls relative to a directory fd (`unlinkat`,
+with or without `AT_REMOVEDIR`, and `openat` of a directory: `Unlinkat`, `Rmdirat`, `Openat`; 2026-12-06,
+#88, pending review) are covered as the other calls on a directory fd, on an fd of a covered directory
+(by inode), and only on a name that fits (`PathFits`, at most 255 bytes). -/
 def IoCovers (S : IoSet) (o : String) (v : val) (st : OsState) : Prop :=
   match o with
   | "Fsync" | "Close" | "Fstat" =>
@@ -116,6 +119,11 @@ def IoCovers (S : IoSet) (o : String) (v : val) (st : OsState) : Prop :=
       FdOpen st fd d ∧ S.ino st d.ino ∧ cmd.toNat = F_OFD_SETLKW
   | "DirReadNext" => ∃ (fd : w64) (df : OsDirFd), v = #fd ∧ st.proc.dfds !! fd = some df ∧
       S.ino st df.ino
+  | "Unlinkat" | "Rmdirat" => ∃ (k : Nat) (fd : w64) (b : GoString) (df : OsDirFd),
+      v = PairV (osTokV k) (PairV (#fd) (#b)) ∧ st.proc.dfds !! fd = some df ∧ S.ino st df.ino ∧
+      PathFits b
+  | "Openat" => ∃ (fd : w64) (b : GoString) (df : OsDirFd), v = PairV (#fd) (#b) ∧
+      st.proc.dfds !! fd = some df ∧ S.ino st df.ino ∧ PathFits b
   | _ => False
 
 /-- The outcome `e'` of the operation `o` has errno 0: a success. For a directory read
@@ -126,7 +134,7 @@ the user's approval of option (A)): so a covered blocking request ends with errn
 fails (the semantics' only step to a call is the same call's wait). -/
 def ErrnoZero (o : String) (e' : Expr) : Prop :=
   match o with
-  | "PWriteFinish" | "Fstat" | "PRead" | "Open" => ∃ r : val, e' = osRes r 0
+  | "PWriteFinish" | "Fstat" | "PRead" | "Open" | "Openat" => ∃ r : val, e' = osRes r 0
   | "OfdLock" => e' = Val (#(0 : w64)) ∨ ∃ w : val, e' = ExternalOp fsExt.name "OfdLock" (Val w)
   | "DirReadNext" => ∃ (b : GoString) (dn e : w64), e' = Val (PairV (#b) (PairV (#dn) (#e))) ∧
       (e = 0 ∨ e = ENOENT)
@@ -145,7 +153,10 @@ since 2026-11-23, the user's approval for claim #34, `wal.Exist`): of the call `
 `v`, from `st`: `ENOENT` when the path has no entry and its parent is a directory (the last
 component's lookup finds nothing: `unlink(2)`, `rmdir(2)`, and `open(2)` without `O_CREAT` from a
 state with a free fd, the result fd `-1`); `EISDIR` for an `unlink` of a directory; `ENOTEMPTY` for an
-`rmdir` of a directory with an entry. Nothing for any other case or call (an `open` with no free fd
+`rmdir` of a directory with an entry; and the same two of the calls relative to a directory fd
+(2026-12-06, #88, pending review): `EISDIR` for an `unlinkat` without `AT_REMOVEDIR` of a name holding
+a directory, `ENOTEMPTY` for an `unlinkat` with it of a name holding a directory with an entry
+(`examples/osfs/semantics/meta_at_calls.go`, measured). Nothing for any other case or call (an `open` with no free fd
 included: Linux takes the fd first, `EMFILE`, and `NoMapLockErr` speaks of it). Each case is one
 where the semantics has no success (`Impl.lean`: `Unlink` succeeds only on a file, `Rmdir` only on an
 empty directory, both only where the entry exists; `Open` without `O_CREAT` only where the path
@@ -162,6 +173,13 @@ def PathErrno (o : String) (v : val) (st : OsState) (e' : Expr) : Prop :=
   | "Open" => ∃ (k : Nat) (p : GoString) (fl : w64), v = PairV (osTokV k) (PairV (#p) (#fl)) ∧
       ((fl.toNat / O_CREAT % 2 = 0 ∧ st.lookup p = none ∧ st.ParentDir p ∧ ∃ fd, FdFree st fd) →
         e' = osRes (#(-1 : w64)) ENOENT)
+  | "Unlinkat" => ∃ (k : Nat) (fd : w64) (b : GoString) (df : OsDirFd),
+      v = PairV (osTokV k) (PairV (#fd) (#b)) ∧ st.proc.dfds !! fd = some df ∧
+      ((∃ j, st.tree.entry df.ino b = some (.dir j)) → e' = Val (#EISDIR))
+  | "Rmdirat" => ∃ (k : Nat) (fd : w64) (b : GoString) (df : OsDirFd),
+      v = PairV (osTokV k) (PairV (#fd) (#b)) ∧ st.proc.dfds !! fd = some df ∧
+      ((∃ j c n, st.tree.entry df.ino b = some (.dir j) ∧ st.tree.entry j c = some n) →
+        e' = Val (#ENOTEMPTY))
   | _ => True
 
 end noIoErr
@@ -172,8 +190,10 @@ from that state (`ErrnoZero`). It excludes, on those files: a failing `fsync`/`f
 `ENOSPC`, `EDQUOT`); a `pwrite` ending with an errno (`EIO`, `ENOSPC`, `EDQUOT`, `EINTR`) where a write
 of at least one byte could land (its offset below `maxBytes`, or no data); a failing `ftruncate` or
 `fallocate` of a size up to `maxBytes`; a failing `fstat`, `pread` or `close` of a covered file, or
-`fsync`/`close` of a covered directory; and a failing `open`, `rename`, `mkdir`, `unlink` or `rmdir`
-on a covered path that fits (`PathFits`) where the call can succeed (the path resolves as the call
+`fsync`/`close` of a covered directory; a failing `open`, `rename`, `mkdir`, `unlink` or `rmdir`
+on a covered path that fits (`PathFits`), and (since 2026-12-06, #88, pending review) a failing
+`unlinkat` (with or without `AT_REMOVEDIR`) or `openat` of a directory, on a name that fits under an fd
+of a covered directory, where the call can succeed (the path resolves as the call
 needs; the model always has a free fd for `open`, so `EMFILE`/`ENFILE` are excluded too, which the
 environment's fd limits make true: `Impl.lean`'s "Environment", `env_config.go`). Since 2026-11-19 also: a failing blocking OFD lock request (`fcntl` with
 `F_OFD_SETLKW`) on a covered file that no other description conflicts with (`LockConflict`: another
```

## Theorems whose statements contain the assumption

Directly (`NoIoErr`/`FsNoErr` in the statement's file; the assumption's text is `IoCovers`' through
`NoIoErr`):
- `bbolt_etcd_robust` (Spec/.../examples/bbolt/etcdapi/TopLevelRobustness.lean; not proved yet)
- `netscw_robust` (examples/bbolt/netscw)
- `etcd_robust`, `etcd_robust_nocrash` (examples/etcd/dist)
- `putget_safe` (examples/etcd/dist/putget)
- `etcd_restart_robust_single_process` (examples/etcd/all)
- `mvccfull_robust` (and `mvccfull_safe`, Results) (examples/mvccfull)
- `k8s_robust_nocrash` (examples/k8s/dist), `k8s_robust_single_process` (examples/k8s/all)
- `etcd_wal_safe` (WalTester)

Every theorem over `fsExt` (H39's list, #88 7456898728) sees the semantics change (the new steps and
R2's PathFits); those that take `NoIoErr` through the definitions they are stated in are among them:
`etcd_kv_safe_nocrash`, `putgetK_safe`, `kvraft_robust`, `kvraft_robust_example`, `kvsimple_robust`,
`kvraft_udp_robust`, `kvraft_udp_robust_example`, `hraft_robust`, `hraft_nocrash_robust`,
`quepaxa_robust`, `grpcdriver_robust`, walfs's `crash_robust`, `dirswap_crash_robust`,
`seglog_crash_robust`, crashlog's `crash_robust`, `bootCrashRobust`; Results-level: kvdurable,
kvfile, `etcdstart`, `RaftNoAx`, `WalTester`. (To confirm the exact set with
`etc/tcb-report.py --roots` once the branch builds: the statement text of each is unchanged, the
meaning of `NoIoErr` inside it moves.)

The directory-read clause (item 2) is in the environment every theorem over `fsExt` assumes (`Impl.lean`'s
"Environment"), so it reaches the same list; no Lean statement text changes (docstrings only).
To confirm with `etc/tcb-report.py --roots` once the branch builds.

### Held text of item 5 (git show aab2e971ac, the trusted file)
```diff
@@ -297,7 +297,9 @@ variable [GooseExts] [GoGlobalContext]
 inode at the step: `flock` and `mmap` on an fd of the file, `munmap` and `madvise` (2026-11-17,
 pending the user's review) of a mapping of it, by its base; or an `open`
 of a path `S` covers (by path, its argument) from a state with **no free fd** (`FdFree`: every
-nonnegative fd taken; 2026-11-17, pending the user's review). -/
+nonnegative fd taken; 2026-11-17, pending the user's review); or, as that `open`, an `openat` of a
+directory (`Openat`) under an fd of a directory `S` covers (by inode at the step) from a state with no
+free fd (2026-12-06, #88, coordinator-E's decision, pending review). -/
 def MapLockCovers (S : IoSet) (o : String) (v : val) (st : OsState) : Prop :=
   match o with
   | "Flock" => ∃ (fd how : w64) (d : OsFd), v = PairV (#fd) (#how) ∧ FdOpen st fd d ∧ S.ino st d.ino
@@ -306,6 +308,8 @@ def MapLockCovers (S : IoSet) (o : String) (v : val) (st : OsState) : Prop :=
       st.proc.maps !! base = some m ∧ S.ino st m.ino
   | "Open" => (∃ (t : Nat) (p : GoString) (fl : w64), v = PairV (osTokV t) (PairV (#p) (#fl)) ∧
       S.path p) ∧ ∀ fd, ¬ FdFree st fd
+  | "Openat" => (∃ (fd : w64) (b : GoString) (df : OsDirFd), v = PairV (#fd) (#b) ∧
+      st.proc.dfds !! fd = some df ∧ S.ino st df.ino) ∧ ∀ fd, ¬ FdFree st fd
   | "Madvise" => ∃ (base : Loc) (w : val) (m : OsMap), v = PairV (#base) w ∧
       st.proc.maps !! base = some m ∧ S.ino st m.ino
   | _ => False
@@ -319,10 +323,11 @@ for `mmap`, also the step to itself with no room in the address space (`MmapStal
 call does not return, Go's out of memory; see `NoMapLockErr`); for `open` with no free fd,
 `EINTR` with the fd `-1`, which every model of `open` in `TrustedCode/os.lean` retries, so the Go
 call does not return (out of descriptors, as out of memory; see `NoMapLockErr`), or errno 0 (a
-success, which the semantics does not have with no free fd). -/
+success, which the semantics does not have with no free fd); the same for `openat` with no free fd
+(`os.RemoveAll`'s model retries its `EINTR`, `modelOpenDirAtLoop`; 2026-12-06, #88). -/
 def MapLockOk (o : String) (v : val) (e' : Expr) : Prop :=
   match o with
-  | "Open" => (∃ r : val, e' = osRes r 0) ∨ e' = osRes (#(-1 : w64)) EINTR
+  | "Open" | "Openat" => (∃ r : val, e' = osRes r 0) ∨ e' = osRes (#(-1 : w64)) EINTR
   | "Flock" => e' = Val (#(0 : w64)) ∨
       (∃ (fd how : w64) (ex : Bool), v = PairV (#fd) (#how) ∧ flockReq how.toNat = some (some ex, true) ∧
         e' = Val (#EAGAIN)) ∨
@@ -355,7 +360,11 @@ Go call does not return there: fd exhaustion is treated as memory exhaustion (`m
 covered `open` that resolves its path never fail. Linux's own limit is far below the model's
 (`EMFILE` at `RLIMIT_NOFILE`, `examples/osfs/semantics/assumption_no_map_lock_err.go`), and `NoIoErr`
 already excludes `EMFILE` on a covered path wherever the model has a free fd; the model's state with
-none takes `2 ^ 63` opens, more than a run's steps (`receiptBound`). With a free fd this clause says
+none takes `2 ^ 63` opens, more than a run's steps (`receiptBound`). The same of an `openat` of a
+directory under an fd of a covered directory (2026-12-06, #88, coordinator-E's decision, pending
+review: `os.RemoveAll`'s model, whose `nil` on `ENOENT` from `openat` must mean the name is gone):
+with no free fd it fails with `EINTR`, retried (`modelOpenDirAtLoop`); with a free fd `NoIoErr` and
+the environment's fd limits (`Impl.lean`'s "Environment") already exclude `EMFILE` there. With a free fd this clause says
 nothing (the two assumptions name disjoint steps, `noIoErr_noMapLockErr_keeps`).
 
 What it does **not** exclude: a blocking `flock` request's wait on a conflict (the semantics has no
```

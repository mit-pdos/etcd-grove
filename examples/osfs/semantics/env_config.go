//go:build linux

package semantics

import (
	"os"
)

// The target stock-ext4 configuration (environment assumption): the only machine the
// semantics claims to describe.
//
// Decision: Linux 7.0 on x86-64 with 4 KiB pages and no swap; one local ext4
// filesystem made by mkfs.ext4 with its defaults (4 KiB blocks, extents, a
// journal; no bigalloc, fast_commit, casefold, inline_data), mounted with
// ext4's default options (data=ordered, delalloc, dioread_nolock, barriers;
// any commit= interval); the process's RLIMIT_FSIZE unlimited; Go 1.27.3.
// notes/axiom-review/fs-config/check.sh checks a machine against the stock-ext4 configuration, and every
// experiment makes its filesystem with fs-config/mkfs-mount.sh.
//
// Lean: Impl.lean's header, "The stock-ext4 configuration"; pageIn (4096-byte pages, which
// on the stock-ext4 configuration are the blocks).
//
// Why this one: it is a reasonable etcd deployment (etcd's hardware guide
// recommends local SSD storage; ext4 made and mounted with its defaults is the
// root filesystem of Ubuntu's and Debian's installers and of most cloud
// images; etcd needs no special mount option), and every claim of the
// semantics is tested or argued for it alone. What the stock-ext4 configuration fixes, the semantics
// relies on:
//   - 4 KiB blocks = pages: a page past the size has no block of its own
//     shared with the end (durable zeros, data_durable_zeros.go);
//   - dioread_nolock: a new block may come back zeros under its size
//     (measured); data=ordered: never stale bytes;
//   - RLIMIT_FSIZE unlimited: a write is not cut short by the limit (Go's
//     WriteAt would retry into EFBIG; measured outside the stock-ext4 configuration with ulimit -f 6,
//     fs-v2-r4.md N2);
//   - no swap (an etcd deployment's usual setting; nothing in the model
//     depends on it now that tears are byte-level).
//   - no Linux security module denies a file lock on the roots' files
//     (security_file_lock, called by flock(2) and fcntl's lock commands
//     before any lock; 2026-11-19): a lock request that the lock rule lets
//     succeed is refused only by an error NoIoErr names (assumption_no_io_err.go).
//   - no fd is closed while a lock call on it is in flight (2026-11-19, the
//     user's decision on the attack's finding F1'): env_no_close_during_lock.go.
//   - fds within the limits (2026-11-19, the user's decision on the attack's
//     finding F2'): at every open(2) and openat(2) (os.RemoveAll holds one
//     fd per directory level below its target, so this also bounds the
//     depth of the trees it removes) the process holds fewer fds than its
//     RLIMIT_NOFILE soft limit (which Go's syscall init raises) and the
//     system's open files are below fs.file-max, so open gives no EMFILE or
//     ENFILE. The model always has a free fd (FdFree is unbounded), so
//     NoIoErr lets no covered open fail on it (assumption_no_io_err.go; the
//     contrast measured: TestNoIoErrEmfile, EMFILE with the soft limit at 64;
//     ENFILE from the kernel source, alloc_empty_file, not measured). etcd's
//     own files are few (the WAL's locked segments, bbolt's db), but its
//     sockets, one per client connection, count toward the same limit: the
//     clause is the deployment's (a limit above what its clients need).
//   - permissions (2026-11-19, the user's approvals via etcd-grove-03, after
//     the attack A2 on PathErrno and the attack on its fix): the process may
//     search every ancestor of every root, search, read and write every
//     directory of the roots' trees, and read and write every file in them
//     (no EACCES from inode_permission on the walk, on an open for writing,
//     nor on an open or openat of a directory, which needs read: os.RemoveAll
//     opens every directory below its target; the read added 2026-12-06,
//     #88 R2, finding F2 of notes/axiom-review/fs-r2-pathfits.md,
//     coordinator-E's decision, held for Upamanyu's and Frans's review; a
//     statement about the tree at boot: the program's own mkdirs grant their
//     owner read, write and search, meta_perm_owner.go, given the umask
//     clause held with this text on branch i88w-permenv (review R1: under
//     umask 0o400 a mkdir(0o700) is not readable); contrast measured as
//     nobody: TestNoIoErrPermDirRead, a 0o300 directory makes RemoveAll fail
//     with EACCES); no
//     directory's sticky bit denies a removal or rename in it; no entry has
//     the immutable or append-only attribute; the sysctls
//     fs.protected_symlinks and fs.protected_regular deny nothing (a
//     symlink named as a call's last component in a sticky world-writable
//     directory, such as a root's ancestor that Open's outside case opens;
//     an O_CREAT open of a file in one); if the filesystem is reached through an
//     idmapped mount, the mount maps the process's fsuid and fsgid (else
//     may_create gives EOVERFLOW); and no Linux security module, seccomp
//     filter or fanotify permission event denies or fails a call on them
//     (may_delete, may_create, inode_permission and the LSM hooks return no
//     EPERM/EACCES; no SECCOMP_RET_ERRNO; no FAN_DENY): the errnos PathErrno
//     names come from the lookup, not from a check that precedes it, and a
//     call NoIoErr lets succeed is refused by none of these
//     (assumption_no_io_err.go; contrasts measured: TestNoIoErrPermissions,
//     TestNoIoErrPermAncestor, TestNoIoErrPermFileWrite, TestNoIoErrPermDirRead,
//     TestNoIoErrProtectedSymlinks, TestNoIoErrProtectedRegular; the
//     idmapped mount, seccomp and fanotify: from the kernel source
//     (fs/namei.c may_create's fsuidgid_has_mapping; kernel/seccomp.c;
//     fs/notify/fanotify), not measured). The clause is stated for files
//     and directories whose modes grant the owner that access; the
//     program's own creates and mkdirs keep it so, since the models are
//     stuck on a create whose perm lacks owner rw or a mkdir whose mode
//     lacks owner rwx (etcd-grove#88, 2026-12-06; meta_perm_owner.go:
//     measured as nobody, such modes give EACCES on the later open or
//     walk). The process umask has no owner bits (umask & 0o700 = 0), so
//     the modes the models allow keep the owner's access (measured as a
//     contrast in meta_perm_owner_test.go, TestPermOwnerUmask); no
//     translated code can change the umask (syscall.Umask, unix.Umask are
//     names only: Code/syscall/chunk0.lean,
//     Code/golang_org/x/sys/unix/chunk0.lean; Perennial's syscall too).
//     No covered directory has a default ACL whose user:: entry lacks rwx
//     (under a default ACL the kernel ignores the umask and masks the mode
//     with the ACL's entries, so a 0o600 create or 0o700 mkdir below one
//     with user::r-x gives 0o400 or 0o500; measured as a contrast in
//     meta_perm_owner_test.go, TestPermOwnerDefaultACL; a directory the
//     program makes inherits its parent's default ACL, so this holds of it
//     too); no translated code can set an ACL (syscall.Setxattr,
//     syscall.Removexattr, unix.Setxattr, unix.Lsetxattr, unix.Fsetxattr
//     and the raw syscall.Syscall/Syscall6/RawSyscall are names only:
//     Code/syscall/chunk0.lean, Code/golang_org/x/sys/unix/chunk0.lean;
//     Perennial's syscall too, Perennial/Code/syscall/chunk0.lean).
//
// Outside the stock-ext4 configuration (xfs, data=journal, 1-2 KiB blocks, other kernels): not
// described until tested on their own.
func Config(dir string) {
	f, _ := os.Create(dir + "/f")
	// on the stock-ext4 configuration: f is on ext4 with 4 KiB blocks, mounted with default options
	f.Close()
}

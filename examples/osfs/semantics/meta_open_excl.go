//go:build linux

package semantics

import (
	"errors"
	"os"
)

// open(2) with O_CREAT|O_EXCL: create a new file or fail, atomically (trusted
// semantics; 2026-12-06, #88, for examples/bbolt/etcdapi's server.snapshot;
// pending review, notes/axiom-review/README.md).
//
// Decision: Open accepts O_EXCL only together with O_CREAT and without O_TRUNC
// (an access mode other than 3, with or without O_CLOEXEC: OpenExclOk); any
// other use of O_EXCL is stuck, as every flag the extension does not support
// (OpenFlagsOk). With O_CREAT|O_EXCL the step succeeds only where the path does
// not resolve at the step (st0.lookup p = none), creating the file as O_CREAT
// does (OpenEffect's none case: a fresh inode, its create logged); where the
// path names a file or a directory it fails, with no effect: the failure
// disjunct's st' = st0, or OpenEffect of an existing file without O_TRUNC,
// which is st0 too (a directory has no OpenEffect with O_CREAT). Its errno is
// any nonzero errno but ENOENT (meta_enoent.go): the semantics does not pin
// EEXIST, and NoIoErr does not either (its PathErrno names open only without
// O_CREAT; with O_EXCL onto an existing name the semantics has no success, so
// NoIoErr asks nothing of the step).
//
// Lean: GooseLang/Ext/Fs/Impl.lean: O_EXCL (0x80), OpenExclOk, IsFsStep's
// "Open" (the flags OpenFlagsOk fl ∨ OpenExclOk fl; excl, and the success
// disjunct's premise excl = true → st0.lookup p = none). The specs:
// Spec/os/OpenFileExclS.lean (os.OpenFile.specCreateExclS).
//
// Allowed: an absent name is created (empty, a fresh inode) and opened, or the
// call fails (any errno), perhaps having created the file (as O_CREAT); an
// existing file or directory: the call fails with no effect.
// Excluded: opening an existing file (or truncating it); a success onto an
// existing directory; two O_CREAT|O_EXCL opens of one absent name both
// succeeding.
//
// Why: documented and measured. POSIX open(): "O_EXCL: If O_CREAT and O_EXCL
// are set, open() shall fail if the file exists. The check for the existence
// of the file and the creation of the file if it does not exist shall be
// atomic with respect to other threads executing open() naming the same
// filename in the same directory with O_EXCL and O_CREAT set. If O_EXCL and
// O_CREAT are set, and path names a symbolic link, open() shall fail with
// [EEXIST], regardless of the contents of the symbolic link." open(2): "In
// general, the behavior of O_EXCL is undefined if it is used without O_CREAT.
// There is one exception: on Linux 2.6 and later, O_EXCL can be used without
// O_CREAT if pathname refers to a block device." Kernel source (Linux 7.0,
// fs/open.c and fs/namei.c, read, not exhaustively): build_open_flags sets
// LOOKUP_EXCL and O_NOFOLLOW for O_CREAT|O_EXCL (a trailing symlink is not
// followed); the last component is looked up and created under the parent's
// i_rwsem (open_last_lookups, lookup_open); do_open returns -EEXIST when
// O_EXCL is set and the file was not created by this call (FMODE_CREATED),
// before handle_truncate. Filesystem-independent
// (VFS); ext4's ext4_add_entry also refuses a matching entry.
//
// O_EXCL without O_CREAT is left stuck (the conservative choice: Linux
// ignores it for a regular file or a directory, measured below, but no program
// here uses it), and O_CREAT|O_EXCL|O_TRUNC too (measured: no truncation of
// an existing file; the model's failure disjunct would allow OpenEffect's
// truncation, so that combination would need its own rule).
//
// Measured on the stock-ext4 configuration (meta_open_excl_test.go, run by run-models-on-stock-ext4.sh with Go
// 1.27.3, 2026-12-06; raw logs /shared/tmp/zeldovich-coordinator/issue88w/h43/):
// TestOpenExcl: os.OpenFile(name, O_RDWR|O_CREATE|O_EXCL, 0o600) onto an
// existing file (its inode, size and bytes unchanged), an empty directory, a
// non-empty directory, a symlink to a file, a symlink to a directory and a
// dangling symlink (the target not created) each fails with EEXIST
// (os.ErrExist) and changes nothing; onto an absent name it creates an empty
// regular file, opened read-write. TestOpenExclRace: of two goroutines
// opening one absent name with O_CREATE|O_EXCL, exactly one succeeds in every
// round (the other EEXIST). TestOpenExclNoCreat: O_EXCL without O_CREAT opens
// an existing file and fails with ENOENT on an absent name (ignored).
// TestOpenExclTrunc: O_CREAT|O_EXCL|O_TRUNC onto an existing file: EEXIST, no
// truncation.
//
// Needed for etcd: examples/bbolt/etcdapi's server.snapshot opens the
// snapshot's file with os.O_RDWR|os.O_CREATE|os.O_EXCL after removing any old
// one (os.Remove, whose result it ignores), as etcd's snapshot receivers
// create a fresh file.
func OpenExcl(dir string) {
	fn := dir + "/snap"
	os.WriteFile(fn, []byte("old"), 0o600)
	_, err := os.OpenFile(fn, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600)
	_ = errors.Is(err, os.ErrExist) // here always true
	// allowed:  fn = "old", same inode; err != nil
	// excluded: a *File on fn; fn truncated
	os.Remove(fn)
	f, err := os.OpenFile(fn, os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600)
	// allowed:  f on a new empty file at fn, err == nil; or err != nil
	_, _ = f, err
}

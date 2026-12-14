//go:build linux

package semantics

import (
	"os"
	"strings"
)

// A path call on a path that does not fit fails and has no effect (trusted
// semantics; 2026-12-06, Upamanyu's decision R2 on mit-pdos/etcd-grove#88,
// comment 7454979800, "in its most conservative form").
//
// Decision: a path that does not fit (PathFits false: 4096 bytes or more,
// PATH_MAX with its NUL, or a component of more than 255 bytes, NAME_MAX)
// gives a path call no success and no effect: open(2) (with or without
// O_CREAT or O_TRUNC, of a file or a directory, and Open's outside case above
// the roots), rename(2) (source or target too long, or both, s = t included),
// mkdir(2), unlink(2), rmdir(2) fail with a nonzero errno and change nothing
// (the call ends; no fd, no create, no truncate, no logged operation). The
// errno is not constrained beyond what each call already says: ENAMETOOLONG is
// allowed, so are ENOENT/ENOTDIR (the walk meets a missing or non-directory
// component before the long one) and the rest (open's ENOENT only where the
// path does not resolve, as before: meta_enoent.go). Nothing else is assumed.
// lstat (LstatDir, used by os.Rename's model) is unchanged: its answers have
// no effect and its "not a directory" answer is already allowed on every path.
// Until 2026-12-06 the semantics did not bound lengths: a longer path was
// given a short one's outcomes, a success included.
//
// NoIoErr (assumption_no_io_err.go) covers a path call only on a path that
// fits (IoCovers: S.path p ∧ PathFits p, each of rename's two), so it never
// excludes this failure: a too-long path is a failure the program sees, not
// an I/O error of the environment.
//
// Lean: GooseLang/Ext/Fs/Impl.lean: PathFits (moved there from
// Assumptions.lean), IsFsStep's "Open" (PathFits p on the success disjunct
// and on the failure's effect), OpenOutside (on its success), "Rename"
// (PathFits s ∧ PathFits t on the RenameOk disjunct, PathFits s on the s = t
// no-op), "Unlink", "Rmdir", "Mkdir" (PathFits p on the disjunct with the
// effect); the header's "Soundness discipline". Assumptions.lean: IoCovers
// (unchanged).
//
// Allowed: on a path that does not fit, any of these calls fails with any
// nonzero errno (ENAMETOOLONG among them), nothing changing.
// Excluded: a success on such a path (an fd, a created file or directory, a
// rename, a removal), and a failure with an effect.
//
// Why: measured on the stock-ext4 configuration (2026-12-06: Linux 7.0.0-1018-gcp, check.sh passed, Go
// 1.27.3, run-models-on-stock-ext4.sh -run 'TestPathTooLong|TestNoIoErrNameTooLong':
// PASS; meta_path_too_long_test.go, TestPathTooLong): for nine paths that do not fit (a
// 256-byte name, absent, under the test directory and in an existing
// directory; a 256-byte directory component; absent paths of 4096 bytes, with
// and without a trailing slash, and of about 5000 bytes, every component of
// at most 200 bytes; and three entries that exist at full paths of 4096 bytes
// or more, a file, a directory and a file in it, made through mkdirat/openat
// from a directory fd), each of open (O_RDONLY, O_RDWR, O_WRONLY|O_TRUNC,
// O_RDWR|O_CREAT, O_RDWR|O_CREAT|O_TRUNC, O_RDONLY|O_CLOEXEC), mkdir, unlink,
// rmdir, rename (onto it from a file and from a directory; from it onto an
// absent name, onto an empty directory that fits and onto itself), lstat and
// stat failed, every one with ENAMETOOLONG, and so did the os functions over them (OpenFile, Open,
// ReadDir, WriteFile, Mkdir, MkdirAll, Remove, Rename either way, Stat,
// Lstat); and every entry under the test directory (read through *at calls,
// the deep ones included) kept its inode, mode, size, link count, mtime,
// ctime and contents. Documented: getname (fs/namei.c) copies at most
// PATH_MAX bytes and fails with ENAMETOOLONG before any walk; ext4_lookup
// fails with ENAMETOOLONG on a name longer than EXT4_NAME_LEN (255) before
// any change; every modelled call looks its last component up before acting.
// Support for NoIoErr's scoping: assumption_no_io_err_test.go,
// TestNoIoErrNameTooLong (the 255-byte name succeeds, the 256-byte one fails).
//
// RemoveAll (finding, 2026-12-06): Go's removeAllFrom (removeall_at.go)
// works through unlinkat/openat relative to a directory fd, with names of at
// most 255 bytes, so it removes entries whose full path does not fit
// (measured: TestPathTooLongRemoveAll, RemoveAll of a directory holding a file
// at a full path of more than 4096 bytes returns nil and removes it). Until
// the same day the model (models/os/model.go, modelRemoveAllFrom;
// model_os_removeall.go) named each entry by its full path, so under this
// decision it could not remove such an entry. Resolved (coordinator-E's
// decision (a)): the extension has the calls relative to a directory fd
// (meta_at_calls.go), which check only the name's length, and the model's
// removeAllFrom uses them as Go's does (TestAtRemoveAllModel).
//
// Who needs it: a client whose paths are built from a directory of unbounded
// length (the #88 workload's defrag: bolt.Open(dir/db.tmp) then
// os.Rename(dir/db.tmp, dir/db)) relies on the too-long create failing, as
// Linux makes it fail, instead of a premise bounding the directory's length.
func PathTooLong(dir string) {
	long := dir + "/" + strings.Repeat("b", 256)
	f, err := os.OpenFile(long, os.O_RDWR|os.O_CREATE, 0o600)
	// allowed: err != nil (ENAMETOOLONG, or any errno), nothing created
	// excluded: err == nil
	_, _ = f, err

	err = os.Rename(dir+"/f", long)
	// allowed: err != nil, dir/f still there
	// excluded: err == nil, or dir/f gone
	_ = err
}

//go:build linux

package semantics

// The calls relative to a directory fd check only their name's length
// (trusted semantics; 2026-12-06, coordinator-E's decision (a) on R2,
// mit-pdos/etcd-grove#88 comment 7456919906; pending review).
//
// Decision: three operations act on an entry by its name under an open fd of
// its directory, with no walk: unlinkat(fd, b, 0) (Unlinkat), unlinkat(fd, b,
// AT_REMOVEDIR) (Rmdirat) and openat(fd, b, O_RDONLY|O_DIRECTORY|O_NOFOLLOW|
// O_CLOEXEC) (Openat). Each acts on the entry b of the directory the fd is on
// (the fd follows its directory across renames, and a removed directory has
// no entries), with the outcomes of unlink, rmdir and open of a directory: a
// file's name removed, an empty directory removed, a fresh fd of the
// directory b names; any case may fail with any nonzero errno, with or
// without the effect (an openat without it; an openat's failure, ENOENT
// included, says nothing of b, unlike open's, whose ENOENT means no entry:
// a superset of Linux's, where openat's ENOENT is also only for no entry or
// a removed directory). Success, and any effect, only
// when the name fits (PathFits of a name: at most 255 bytes, NAME_MAX);
// nothing about the length of any path to the directory, which may be 4096
// bytes or more. b must be a name (NameOk: no '/', not empty, not . or ..):
// any other is stuck. Each unlinkat is a call (CallBegin, for the log's
// order), whose path the step does not read.
//
// os.RemoveAll's model (models/os/model.go, modelRemoveAllFrom) is Go's
// removeAllFrom over these: it removes entries whose full path does not fit,
// as Go's does (meta_path_too_long.go, "RemoveAll"). Each pass reads the
// directory through its fd in chunks, each any prefix of what is left
// (gomodel.Choose() ends one early, as Go's Readdirnames(1024) stops at 1024
// names), removing a chunk's names before reading the next, then closes it:
// so a name another thread creates during a pass may be removed, by a later
// pass, before an old name a later chunk reads, as in Go (2026-12-06, F1 of
// notes/axiom-review/fs-r2-pathfits.md: a pass used to read the whole
// directory, which covered Go's chunks only through the steps' failures with
// no effect, and NoIoErr excludes those on covered directories).
//
// NoIoErr (assumption_no_io_err.go): IoCovers covers these calls on an fd of a
// covered directory (by inode) and a name that fits; PathErrno gives an
// unlinkat without AT_REMOVEDIR of a directory EISDIR, and one with it of a
// non-empty directory ENOTEMPTY. A covered openat of a directory succeeds
// only because the environment grants read on every directory of the roots'
// trees (Impl.lean's "Environment", since 2026-12-06: F2 of
// fs-r2-pathfits.md; TestNoIoErrPermDirRead: a 0o300 directory makes
// RemoveAll fail with EACCES as nobody).
//
// Lean: GooseLang/Ext/Fs/Impl.lean: IsFsStep's "Unlinkat", "Rmdirat",
// "Openat" (PathFits b on the success disjunct; NameOk b; the fd in
// proc.dfds; the call's path unconstrained), CallBegin's docstring, the
// header's "Soundness discipline"; Assumptions.lean: IoCovers, ErrnoZero
// ("Openat"), PathErrno ("Unlinkat", "Rmdirat"); TrustedCode/os.lean:
// fsUnlinkat, fsRmdirat, fsOpenDirAt.
//
// Allowed: success of these calls on entries whose full path is 4096 bytes or
// more (through an fd of their directory); any nonzero errno on any of them.
// Excluded: a success or an effect with a name of 256 bytes or more; an effect
// on any other entry than b of the fd's directory.
//
// Why: measured on the stock-ext4 configuration (2026-12-06: Linux 7.0.0-1018-gcp, check.sh passed, Go
// 1.27.3, run-models-on-stock-ext4.sh -v -run 'TestAtCalls|TestAtRemoveAllModel|
// TestPathTooLongRemoveAll|TestPathTooLong$': PASS; meta_at_calls_test.go): in a chain of
// directories whose path passes 4096 bytes, unlinkat of a file, openat of a
// directory and unlinkat(AT_REMOVEDIR) of an empty directory succeed, through
// the fd of their directory, and do what the semantics says (lstat-at
// afterwards); unlinkat of a directory fails with EISDIR, unlinkat
// (AT_REMOVEDIR) of a non-empty one with ENOTEMPTY, and openat of a file with
// ENOTDIR, nothing changing; after the directory is renamed (through *at
// calls) the fd's unlinkat removes the entry at its new place; and with a name
// of 256 bytes, every one of the three fails with ENAMETOOLONG and nothing
// under the test directory changes (every entry's inode, mode, size, link
// count, times and contents, read through *at calls). TestAtRemoveAllModel
// replays the model's RemoveAll (its calls, in its order, through the stubs'
// system calls) on a directory holding a file at a 4116-byte path: it returns
// nil and removes it, as Go's RemoveAll does (TestPathTooLongRemoveAll).
// TestAtRemoveAllChunks measures whether Go's RemoveAll of a directory of
// 2000 files can remove a newly created file x while old names remain, as
// the chunked passes allow. It creates x when the first name observed in
// directory order disappears. The original stock-ext4 measurement on
// 2026-12-06 used f0 as the trigger. In 32 of 40 trials x was removed with
// 485 to 755 old names still there, in 1 after every old name, and in 6 it
// was created after the last read and left in place
// (notes/axiom-review/fs-r2-pathfits/measure-chunks-dirread.txt).
// Documented: do_unlinkat and do_rmdir (fs/namei.c) look the last component up
// in the directory of the fd (filename_parentat from the fd, LOOKUP_PARENT,
// no further walk), after getname's PATH_MAX check of the string passed,
// which is the name; ext4_lookup fails with ENAMETOOLONG on a name longer than
// EXT4_NAME_LEN (255) before any change.

//go:build linux

package semantics

import (
	"os"
)

// os.RemoveAll as Go's removeall_at.go body (trusted model; a draft pending
// review, 2026-11-13; over the calls relative to a directory fd since
// 2026-12-06, #88, meta_at_calls.go).
//
// Decision: the model is Go's body: Remove(path) first (unlink, then rmdir,
// by path), ENOENT being success; then the parent opened (by path); then
// removeAllFrom over the parent's fd, as Go's: unlinkat the entry; on EISDIR,
// EPERM or EACCES, passes of "openat the directory; read it in chunks, each
// any prefix of what is left (Go: 1024 names), removing each chunk's names
// (recursively, under the directory's fd) before reading the next; close"
// (the numbers of chunks and of passes arbitrary: Go reads another chunk
// through the same fd exactly when all of a full chunk's removals failed, and
// makes another pass exactly when the last chunk was full), then
// unlinkat(AT_REMOVEDIR); Go's errors (*PathError, with the paths prefixed as
// Go does). Stuck where the parent's fd is not a directory's (a parent that is
// a file). A CallBegin taken at the start and ended at the return (by a
// LstatDir without effect) makes every directory rename by another thread
// stuck while RemoveAll runs (the model less defined than Go: no proved
// program has such a rename). Until 2026-12-06 the entries below the top were
// named by their paths, which under R2 (meta_path_too_long.go) fail where the
// path does not fit and Go's fd-relative calls do not.
//
// Lean: models/os/model.go: RemoveAll, modelRemoveAllFrom, modelUnlinkLoop,
// modelRmdirLoop, modelOpenLoop, modelUnlinkatLoop, modelRmdiratLoop,
// modelOpenDirAtLoop, modelPathErrorPtr, modelPrefixPath (translated,
// Code/os.lean); the stubs fsUnlinkat, fsRmdirat, fsOpenDirAt, fsWithCall
// (TrustedCode/os.lean); the translated splitPath and endsWithDot; Impl.lean:
// CallBegin, LstatDir, Unlinkat, Rmdirat, Openat, Rename (the stuck clause:
// meta_dir_rename_stuck.go).
//
// Allowed: below, after RemoveAll returns nil, d and everything under it
// gone; after a crash, any prefix of the unlinks and rmdirs in the journal's
// order (children before their directory); an error at any point, with what
// was removed so far removed; a name created by another thread during the
// call removed before an old name (chunks: meta_at_calls.go,
// TestAtRemoveAllChunks). Any errno is ENOENT too, so a RemoveAll may return
// nil having removed nothing (the extension's failures are any errno): a
// proof cannot conclude more from a nil, except under NoIoErr with every inode
// covered (FsNoErrOn) and the path and its parent covered
// (assumption_no_io_err.go: the calls below the top are covered by inode).
// Excluded: d removed while a child of it is not; a rename of a directory by
// another thread during the call (stuck: never in a proved program).
//
// Why: documented (go1.27.3 src/os/removeall_at.go, removeAll and
// removeAllFrom; src/os/root_unix.go, rootOpenDir, removefileat, removedirat);
// measured on C for entries whose path does not fit (meta_at_calls_test.go,
// TestAtRemoveAllModel; meta_path_too_long_test.go, TestPathTooLongRemoveAll)
// and for Go's chunks under a concurrent create (TestAtRemoveAllChunks).
// etcd's wal.Create removes a stale dir.tmp with RemoveAll (and defers
// another), and its renameWAL removes the WAL directory before renaming
// dir.tmp to it.
func RemoveAllTree(dir string) {
	os.MkdirAll(dir+"/d/e", 0o755)
	f, _ := os.Create(dir + "/d/e/f")
	f.Close()
	os.RemoveAll(dir + "/d")
	// allowed: nil with d gone; an error with d, d/e or d/e/f still there
}

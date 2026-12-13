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
// the next 1024 names or up to the directory's end (Go's Readdirnames(1024)),
// removing each chunk's names (recursively, under the directory's fd) before
// reading the next; close", another pass exactly when the last chunk was full
// (did not reach the end: Go's respSize == reqSize), then
// unlinkat(AT_REMOVEDIR); after a full chunk, another chunk through the same
// fd or not (Go: exactly when all of its 1024 removals failed; the model has
// both, more outcomes than Go). Since 2026-12-11 (etcd-grove#92, pending
// review): until then a chunk could end at any name and a pass be the last
// by a choice (gomodel.Choose), so that a RemoveAll of a non-empty directory
// could stop with entries left and fail (ENOTEMPTY) with nothing failing,
// under NoIoErr too, which Go does not. Go's errors (*PathError, with the paths prefixed as
// Go does). Stuck where the parent's fd is not a directory's (a parent that is
// a file). A CallBegin taken at the start and ended at the return (by a
// LstatDir without effect) makes every directory rename by another thread
// stuck while RemoveAll runs (the model less defined than Go: no proved
// program has such a rename). Until 2026-12-06 the entries below the top were
// named by their paths, which under R2 (meta_path_too_long.go) fail where the
// path does not fit and Go's fd-relative calls do not.
//
// Lean: models/os/model.go: RemoveAll, modelRemoveAllFrom, modelReqSize, modelUnlinkLoop,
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
// another thread during the call (stuck: never in a proved program); since
// 2026-12-11, a pass ending, or a chunk ending, before the directory's end
// with fewer than 1024 names read (so, with no failure and nothing else
// touching the tree, an error from RemoveAll of a tree of any size:
// TestRemoveAllChunkSizes).
//
// Why: documented (go1.27.3 src/os/removeall_at.go, removeAll and
// removeAllFrom; src/os/root_unix.go, rootOpenDir, removefileat, removedirat);
// go1.27.3 src/os/dir_unix.go, readdir: `for n != 0`, n counting down from
// the request, so Readdirnames(1024) returns 1024 names unless it reaches the
// end, or fails, first; removeall_at.go:87-153, reqSize, respSize, numErr);
// measured on the stock-ext4 configuration for entries whose path does not fit (meta_at_calls_test.go,
// TestAtRemoveAllModel; meta_path_too_long_test.go, TestPathTooLongRemoveAll)
// and for Go's chunks under a concurrent create (TestAtRemoveAllChunks);
// measured (models_test.go, TestRemoveAllChunkSizes) for trees around the chunk
// size: nil and nothing left for 0, 1, 1023, 1024, 1025, 2048, 2049 and 3000
// files, and for a directory of 1500 subdirectories of 2 files each; measured
// (models_test.go, TestReaddirChunksFreshFd) that Readdirnames(1024) on a fresh
// directory fd returns exactly 1024 names while 1024 are left and every name
// left otherwise (so a fresh fd's first read of a non-empty directory is never
// empty, and a chunk short of 1024 is the end), that a fresh fd opened after
// removals returns exactly the names left, and that unlinkat (with and without
// AT_REMOVEDIR) and openat of an absent name, or of one a chunk returned but
// since removed, fail with ENOENT and change nothing. Both, and
// TestAtRemoveAllChunks, passed on the stock-ext4 configuration on 2026-12-13 (Linux 7.0.0-1014-aws:
// notes/axiom-review/fs-config/out/osmodel-v5-stock-ext4-run-2026-12-13-*.txt).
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

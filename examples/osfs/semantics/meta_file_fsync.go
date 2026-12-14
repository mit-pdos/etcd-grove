//go:build linux

package semantics

import (
	"os"
)

// A file fsync commits no name, not even the file's own creation
// (documented; changed 2026-12-09, the PI's ruling).
//
// Decision: fsync and fdatasync of a regular file make its data and size
// durable, and nothing of the directory tree: not the log entry that named
// the file in its directory, not a later rename or removal of it, not
// another file's creation. Only a directory fsync commits names
// (meta_dir_fds.go: every logged operation). A failed fsync commits nothing
// (data_failed_fsync.go). fdatasync is treated as fsync.
//
// Lean: Impl.lean: the Fsync step (OsFile.synced of the file; the tree, its
// log and FsState.committed unchanged), MachineCrash (a crash keeps only the
// committed entries for sure), DirSync. Untrusted consequences: World.lean
// treeFrame_data (Fsync's case), CommitMono.lean.
//
// Allowed: after the crash below, no f at all, or f = "data" (the name is
// not durable until dir is synced; whenever f survives, its data does).
// Excluded: f empty or without its data once it is named after the crash.
// In the second function, after the crash: f, g, or neither.
//
// Why: the fsync(2) man page (Linux man-pages, DESCRIPTION): "Calling
// fsync() does not necessarily ensure that the entry in the directory
// containing the file has also reached disk. For that an explicit fsync() on
// a file descriptor for the directory is also needed." The trusted semantics
// promise nothing the documentation disclaims (the PI, 2026-12-09: "if fsync
// explicitly says that's not guaranteed, then our specs should not guarantee
// it"). The stock-ext4 configuration does commit the creation (measured, 2026-12-04:
// notes/axiom-review/fs-newname/results.md, ext4's i_datasync_tid), and from
// 2026-12-04 to 2026-12-09 the model promised it (OsState.commitCreated,
// reviewed in notes/axiom-review/fs-fsync-newname-review.md); a measurement
// of the stock-ext4 configuration is not enough to promise what the interface disclaims. The model is
// weaker than the stock-ext4 configuration here, which is sound. Programs that relied on it: bbolt's
// Open (never syncs the directory: the caller's job,
// nonissues/bbolt-create-dir-not-synced.md) and our examples
// examples/bbolt/etcdapi and examples/bbolt/netscw, which now sync the
// directory after bolt.Open.
func FileFsyncNoName(dir string) {
	f, _ := os.Create(dir + "/f")
	f.WriteAt([]byte("data"), 0)
	f.Sync()
	// crash here
	// allowed: no f; f = "data"
	// the model never gives: f empty or without its data
}

// FileFsyncRenameNotCommitted: the sync commits neither the create nor a
// later rename.
func FileFsyncRenameNotCommitted(dir string) {
	f, _ := os.Create(dir + "/f")
	f.WriteAt([]byte("data"), 0)
	os.Rename(dir+"/f", dir+"/g")
	f.Sync()
	// crash here
	// allowed: neither f nor g; f = "data" (the rename lost); g = "data"
	// the model never gives: f or g without its data
}

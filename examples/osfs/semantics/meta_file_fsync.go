//go:build linux

package semantics

import (
	"os"
)

// A file fsync commits the file's creation, and no other name (measured;
// changed 2026-12-04, pending the user's review).
//
// Decision: fsync and fdatasync of a regular file make its data and size
// durable and, if the file was created since the boot, its creation: the
// log entry that named it in its directory (and, by the journal's order, every
// entry that took effect before the create's call began, env_journal_order.go).
// The model commits no other metadata operation (not a later rename or removal
// of the file, not another file's creation): a conservative model choice, as
// ext4 commits everything up to the inode's last transaction (i_sync_tid for
// fsync), which may hold them, but nothing the program can rely on promises
// it; a directory fsync commits them all (meta_dir_fds.go). A failed
// fsync commits nothing (data_failed_fsync.go). fdatasync is treated as fsync.
//
// Lean: Impl.lean: the Fsync step (OsFile.synced, then
// OsState.commitCreated: the entries CreatesFile of the synced inode join
// FsState.committed), MachineCrash (a crash keeps the committed entries, and
// what they follow: Closed), DirSync. Untrusted consequences: World.lean
// treeFrame_commitCreated, filesSame_commitCreated; CommitMono.lean
// commitGrows_commitCreated.
//
// Allowed: after the crash below, f = "data" (the create and the data were
// synced); in the renamed variant, f = "data" or g = "data".
// Excluded: no f after its fsync returned; f with lost data once it is named.
// Not claimed: g after f's rename (the model commits no rename at a file fsync).
//
// Why (before 2026-12-04 the model committed no name at a file fsync, which
// was sound but weaker than C: a program that relies on ext4 keeping the name
// of a new file it synced, as bbolt's Open does for its database file,
// nonissues/bbolt-create-dir-not-synced.md, could not be proved):
//   - Measured on C (notes/axiom-review/fs-newname/results.md, 2026-12-04):
//     dm-log-writes, every flush/FUA point replayed and recovered by a kernel
//     mount, commit=60; create, write 64 KiB, fsync (or fdatasync, or no
//     write, or the create in a new unsynced directory, or fdatasync with
//     nothing written, which only the creation's i_datasync_tid commits): 5
//     runs each, the
//     name with all its bytes at the sync's own flush and at every point
//     after it returned; the control (no sync) has no name at any point
//     before the unmount. Also bbolt's Open plus one Update, then a power cut
//     (dm-flakey), the directory never synced: file and commit present in
//     100/100 trials, an unsynced control file gone in 100/100
//     (nonissues/bbolt-create-dir-not-synced/name_test.go).
//   - Linux 7.0 source, fs/ext4: ext4_sync_file -> ext4_fsync_journal waits
//     (ext4_fc_commit -> jbd2_complete_transaction, fast_commit being off on
//     C) for the commit of i_datasync_tid (fdatasync) or i_sync_tid (fsync);
//     __ext4_new_inode sets both to the creating handle's transaction
//     (ext4_update_inode_fsync_trans(handle, inode, 1), ialloc.c), the one in
//     which ext4_create adds the directory entry (ext4_add_nondir, same
//     handle); later updates only raise them, and jbd2 commits transactions
//     in order. So the sync commits the create's transaction and every one
//     before it. It needs the journal (no error or shutdown event: the
//     header's environment) and C's options (no fast_commit, data=ordered).
//
// Reviewed independently 2026-12-04: sound with caveats, no counterexample
// (notes/axiom-review/fs-fsync-newname-review.md; its caveats addressed:
// fdatasync without data measured, the wording above, CreatesFile's guard for
// link/O_TMPFILE, the raw replay output kept). The author's self-review: (1) only the synced inode's creation is committed, so
// a later rename of f, which ext4 may or may not have committed, stays
// optional (its entry is after the create's and is not forced: Follows
// forces only earlier entries, those logged before the create's call began);
// (2) committing the create forces, through Closed, the entries logged before
// the create's call began: by the journal-order assumption they are in the
// create's transaction or earlier, which the sync commits; entries logged
// while the create was in flight are not forced; (3) a file created before
// the boot has no creation entry: nothing new is committed (its name is in
// the durable tree already); (4) a failed sync changes nothing, as before;
// (5) nothing else in the step changed: the data rule (OsFile.synced) is
// the same and no spec changed, so no proved result gets a weaker guarantee
// (the proofs over the extension re-checked); (6) GooseLang/Ext/OsFs (the older per-path extension) keeps its
// own Fsync, unchanged.
func FileFsyncCommitsCreate(dir string) {
	f, _ := os.Create(dir + "/f")
	f.WriteAt([]byte("data"), 0)
	f.Sync()
	// crash here
	// allowed: f = "data"
	// the model never gives: no f; f empty or without its data
}

// FileFsyncRenameNotCommitted: the sync commits the create, not a later rename.
func FileFsyncRenameNotCommitted(dir string) {
	f, _ := os.Create(dir + "/f")
	f.WriteAt([]byte("data"), 0)
	os.Rename(dir+"/f", dir+"/g")
	f.Sync()
	// crash here
	// allowed: f = "data" (the rename lost), g = "data" (not measured: the
	// rule's consequence)
	// the model never gives: neither f nor g
}

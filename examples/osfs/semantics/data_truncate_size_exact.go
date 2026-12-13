//go:build linux

package semantics

import (
	"os"
)

// An ftruncate's size is exact at a crash (model decision, 2026-11-25;
// pending the user's review).
//
// Decision: a crash leaves a file at its size as of its last sync or at a
// size a change since gave it, where an ftruncate (and open's O_TRUNC) gives
// exactly its target and a pwrite or a fallocate any size from the old size
// to its new one (they move the on-disk size in steps); with a change in
// flight, an ftruncate's target exactly, or for a pwrite or fallocate any size
// between a crash size and its target. Compared with the range rule it
// replaced (any size between the smallest and largest since the sync,
// data_sizes_since_sync.go before 2026-11-25), it removes the sizes strictly
// between an ftruncate's old size and its target, landed or in flight.
// (Restated 2026-11-28 as one field, OsFile.crashSizes, in place of
// sizeLo/sizeHi and szCrash: notes/axiom-review/szcrash-restate.md.)
//
// Lean: Impl.lean: OsFile.crashSizes (ofDisk, land, synced),
// OsChangeKind.isTrunc, CrashFile (the size clause); Tests.lean:
// crash_trunc_size_exact.
//
// Allowed: after the crash below, size 16384 (the synced size) or 20007 or
// 32768 (the targets of the two truncates).
// Excluded: any other size, e.g. 24576 (between 20007 and 32768) or 16385.
//
// Why: documented in the source and measured on the stock-ext4 configuration. ext4_setattr
// (fs/ext4/inode.c, Linux 7.0) sets i_disksize to the new size, marks the
// inode dirty and stops the handle in one journal handle, for a growth and a
// shrink alike (a shrink's block freeing after it is completed from the orphan
// list at recovery, at the new size); journal recovery replays a handle whole
// or not at all. Only delayed allocation's writeback (mpage_map_and_submit_extent,
// for pwrite) and ext4_alloc_file_blocks (fallocate, a handle per chunk,
// data_resize_chunks.go) move i_disksize through intermediate sizes.
// Measured: notes/axiom-review/fs-config/trunc-size.sh (a file synced at
// 16384, then a loop of ftruncates to non-page-aligned targets, the device
// frozen at random moments as a power loss and each copy recovered by a
// mount: 40 crashes on 2026-11-25, every recovered size the synced size or one
// of the targets, all 8 of them seen). Again on 2026-11-28 (fk-lean1, Linux
// 7.0.0-1017-aws): 200 crashes, every size in the set, all 8 seen (raw output
// notes/axiom-review/fs-config/out/trunc-size-2026-11-28.txt). Mixed case
// (appends with delayed allocation, an in-place write, truncates down, up and
// to the same size): notes/axiom-review/fs-config/trunc-grow.sh mode mixed,
// raw output out/trunc-grow-mixed-2026-11-28.txt; and grow (DB.grow's
// page-aligned truncates) and bolt (bbolt itself), out/trunc-grow-*.txt;
// counts in notes/axiom-review/fs-szcrash-evidence.md.
//
// Configuration: the rule is claimed for the stock-ext4 configuration only (env_config.go). It rests on
// i_disksize changing for a truncate in one journal handle replayed whole, so
// it is not claimed with fast_commit (size updates replayed from the fast-
// commit area, not the handle), inline_data (small files' data and size in the
// inode), data=journal (data journaled with the size) or nodelalloc (writes
// allocate at write time and move i_disksize differently, the pwrite part of
// the rule): none is the stock-ext4 configuration, and none was measured.
//
// Client: bbolt (C-I1, Proof/go_etcd_io/etcd/server/v3/storage/backend/
// CrashLaws.lean): DB.grow truncates the file to a page-aligned size and
// fsyncs before any page is written past the old end, so a crash in that
// window leaves whole pages (bbolt's fileHoldsM).
func TruncateSizeExact(dir string) {
	f, _ := os.Create(dir + "/f")
	f.Truncate(16384)
	f.Sync()          // size 16384
	f.Truncate(20007) // not synced
	f.Truncate(32768)
	// crash here
	// allowed:  16384, 20007, 32768
	// excluded: 16385, 24576, any other size
}

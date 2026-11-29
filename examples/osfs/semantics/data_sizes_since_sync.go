//go:build linux

package semantics

import (
	"os"
)

// Crash sizes: the sizes a file had since its last sync: the synced size, each
// ftruncate's target exactly, and every size a pwrite or fallocate passed
// through (model decision; with a change in flight,
// data_inflight_pwrite_size.go and data_inflight_truncate_size.go).
//
// Decision: a file records the sizes a crash may leave it at since its last
// successful sync (OsFile.crashSizes; until 2026-11-28 the smallest and
// largest, sizeLo and sizeHi, with szCrash): the size at the sync, and for each
// change landed since, every size between its old and new one for a pwrite or
// fallocate, exactly its target for an ftruncate (data_truncate_size_exact.go);
// a crash gives the file one of them, or, with a change in flight, its target
// for an ftruncate and any size between a crash size and its target for a
// pwrite or fallocate. The size is chosen independently of the bytes
// (data_durable_zeros.go: no ordering of sizes against data). Below, 250 is
// allowed: the WriteAt moved the size through it.
//
// Lean: Impl.lean: OsFile.crashSizes, OsFile.land (adds), OsFile.synced
// (collapses), CrashFile (the size clause), OsChange.target.
//
// Allowed: after the crash below, any size in [100, 300], e.g. 250, which the
// file never had.
// Excluded: a size below 100 or above 300.
//
// Why: the on-disk size (ext4's i_disksize) moves at writeback, a range of
// pages at a time (delayed allocation writes extents in chunks), so it can stop
// at sizes the program never set; a shrink's orphan-list completion changes
// the size before freeing blocks (the audit's "Crash sizes"). Any size in the range covers all of these without
// modelling which. etcd's WAL and bbolt never trust a file's length: they
// check records by CRC and checksummed metas.
func SizesSinceSync(dir string) {
	f, _ := os.Create(dir + "/f")
	f.WriteAt(fill(100, 'a'), 0)
	f.Sync()                       // size 100: crash sizes {100}
	f.WriteAt(fill(200, 'b'), 100) // 300: crash sizes [100, 300]
	f.Truncate(150)                // 150: adds 150, already in
	// crash here
	// allowed:  any size in [100, 300]
	// excluded: 99, 301
}

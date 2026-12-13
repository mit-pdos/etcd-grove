//go:build linux

package semantics

import (
	"os"
)

// A crash during an ftruncate, before it lands: a crash size or exactly its
// target (model decision, 2026-11-29).
//
// Decision: with an ftruncate in flight on a file (FtruncateStart announced it,
// FtruncateFinish has not landed it), a crash may leave the file at one of its
// crash sizes (OsFile.crashSizes: as if the call had not happened) or at
// exactly the ftruncate's target (as if it had), and at no size strictly
// between the two. Its landing (FtruncateFinish, OsFile.land with isTrunc)
// adds exactly the target to crashSizes, so before and after the landing a
// crash allows the same sizes. open's O_TRUNC announces and lands at once
// (the Open step), so it is never in flight.
//
// Lean: Impl.lean: CrashFile (the size clause's in-flight disjunct, the "if
// c.kind.isTrunc" branch: sz = c.target), OsChangeKind.isTrunc,
// OsChange.ofResize (the target), FtruncateStart (BusyAt: at most one change
// in flight per file), FtruncateFinish and OsFile.land (the landed target).
//
// Allowed: after the crash below, S (the synced size) or 20007 (the target).
// Excluded: any other size, e.g. 20008, a page boundary between 20007 and S,
// or S-1.
//
// Why: documented in the source and measured on the stock-ext4 configuration. ext4_setattr
// (fs/ext4/inode.c, Linux 7.0) sets i_disksize to the new size in one journal
// handle, which recovery replays whole or not at all; a shrink's freeing of
// the blocks past it (ext4_truncate, possibly over several transactions) runs
// after that handle and is completed from the orphan list at recovery, at the
// new size. So a crash before the handle commits leaves the old on-disk size,
// one after it the target (data_truncate_size_exact.go: the same rule for
// landed truncates). Measured: notes/axiom-review/fs-config/trunc-grow.sh mode
// trinfl (workload truncgrow trinfl: the file written to S = 32 MiB+1234 and
// synced, then a loop of ftruncate 20007, which frees 8193 blocks, ftruncate S,
// a pwrite of S bytes at 0 in place (the size does not move) and fdatasync, so
// that the crash sizes are only S and 20007; the device frozen at random
// moments as a power loss, each copy recovered by a mount): 150 crashes on
// fk-lean2 (Linux 7.0.0-1017-aws, 2026-11-29), every size S (x150), none
// between; the target 20007 was never caught (the truncate is followed at
// once by the truncate back up, within one journal commit), so the run
// confirms the excluded sizes, not the target's half of the rule, which
// trunc-size.sh measured (data_truncate_size_exact.go) (raw
// output notes/axiom-review/fs-config/out/trunc-grow-trinfl-2026-11-29.txt). A
// freeze cannot tell whether the ftruncate was in flight.
//
// Client: bbolt (C-I1): DB.grow's truncate, data_truncate_grow_whole_pages.go;
// a crash during it leaves the old size or the new, whole pages either way.
func InflightTruncateSize(dir string) {
	const S = 32<<20 + 1234
	f, _ := os.Create(dir + "/f")
	f.WriteAt(fill(S, 'a'), 0)
	f.Sync() // crash sizes {S}
	go f.Truncate(20007)
	// crash here, before the Truncate lands
	// allowed:  S, 20007
	// excluded: 20008, 24576, S-1, any other size
}

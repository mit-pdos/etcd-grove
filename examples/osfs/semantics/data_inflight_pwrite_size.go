//go:build linux

package semantics

import (
	"os"
)

// A crash during a pwrite: any size between a crash size and the write's
// target (model decision, 2026-11-29).
//
// Decision: with a pwrite (or a fallocate) in flight on a file, a crash may
// leave the file at one of its crash sizes (OsFile.crashSizes: its size at the
// last successful sync and the sizes the changes landed since gave it,
// data_sizes_since_sync.go) or at any size between one of them and the
// change's target, the size the file has once the change lands whole
// (OsChange.target: the larger of the size at the start and the end of the
// write). The pwrite's own landing (PWriteFinish) adds the same range to
// crashSizes (OsFile.land), so a crash just before the landing and one just
// after it allow the same sizes.
//
// Lean: Impl.lean: CrashFile (the size clause's in-flight disjunct, the
// "else" branch: ∃ s, f.crashSizes s ∧ min s c.target ≤ sz ∧ sz ≤
// max s c.target), OsChange.ofWrite (the target), PWriteStart (announces the
// change, BusyAt: at most one in flight per file), PWriteFinish and
// OsFile.land (the landed range); fallocate's: FallocStart/FallocFinish
// (data_resize_chunks.go).
//
// Allowed: after the crash below, any size in [16384, 16384+32 MiB], e.g. a
// page boundary in between (where writeback stopped while the write ran).
// Excluded: a size below 16384 or past 16384+32 MiB.
//
// Note: the lower end is any crash size, not only the size at the call (an
// over-approximation, the review S7r's concern 1,
// notes/axiom-review/szcrash-restate.md "S7e"): after f.Truncate(16384);
// f.Sync(); f.Truncate(40960) and a pwrite in place in flight, the model
// allows [16384, 40960], where ext4 gives only 16384 or 40960. Sound, looser
// than the kernel; no client needs the tighter rule.
//
// Why: documented in the source and measured on the stock-ext4 configuration. ext4's
// on-disk size (i_disksize) moves during the write only by delayed
// allocation's writeback (mpage_map_and_submit_extent: up to the end of the
// pages mapped, never past i_size) and ext4_da_do_write_end (to the end of
// the bytes copied), both within [the on-disk size, the write's end]
// (fs/ext4/inode.c, Linux 7.0); journal recovery keeps the size of the last
// committed transaction. Measured: notes/axiom-review/fs-config/trunc-grow.sh
// mode pwinfl (workload truncgrow pwinfl: the file synced at 16384, then a
// loop of one 32 MiB pwrite at 16384, which syncfs(2) every 2 ms makes
// writeback reach while it runs, ftruncate 16384 and fdatasync; the device
// frozen at random moments as a power loss, each copy recovered by a mount):
// 150 crashes on fk-lean2 (Linux 7.0.0-1017-aws, 2026-11-29), every size in
// the set: 16384 x20 and six sizes in between (4194304 x3, 6291456 x6,
// 8388608 x55, 10485760 x54, 12582912 x11, 16777216 x1: writeback's stops,
// never past the write's end) (raw output
// notes/axiom-review/fs-config/out/trunc-grow-pwinfl-2026-11-29.txt). A freeze
// cannot tell whether the pwrite was in flight; the loop spends most of its
// time in it.
//
// Client: none needs more than "a size within the range": etcd's WAL and
// bbolt check records by CRC and checksummed metas, never by a file's length.
func InflightPwriteSize(dir string) {
	f, _ := os.Create(dir + "/f")
	f.Truncate(16384)
	f.Sync() // crash sizes {16384}
	go f.WriteAt(fill(32<<20, 'a'), 16384)
	// crash here, the WriteAt in flight
	// allowed:  any size in [16384, 16384+32 MiB]
	// excluded: 16383, 16384+32 MiB+1
}

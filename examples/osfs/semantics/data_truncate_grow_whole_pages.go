//go:build linux

package semantics

import (
	"os"
)

// A file grown by ftruncate to whole pages comes back at whole pages (the
// client side of data_truncate_size_exact.go; 2026-11-28, evidence for the
// user's review of OsFile.szCrash, now OsFile.crashSizes, notes/axiom-review/fs-szcrash-evidence.md).
//
// Decision: none of its own; it is the smallest program whose panic freedom
// needs data_truncate_size_exact.go's rule. Before 37a88a324f a crash left the
// file any size between its synced size and the largest it had since
// (data_sizes_since_sync.go), so the panic below was reachable in the model
// (size 20007, say); since, only the synced size or a truncate's target.
//
// Lean: Impl.lean: OsFile.crashSizes, CrashFile (the size clause); its client
// proof: Proof/go_etcd_io/bbolt/Crash/Ok.lean, bDur_okS (bbolt's idle crash
// images are bGood, whose size is a multiple of 4096: through
// crashSeen_crashSize, GooseLang/Ext/Fs/CrashFiles.lean, and IdleOk's XsAl);
// without the rule only bDur_okSU (no whole pages) holds.
//
// Allowed: after the crash, size 16384 or 16384+4096*j for a j truncated to.
// Excluded: any unaligned size, so the panic.
//
// Why: measured on the stock-ext4 configuration by notes/axiom-review/fs-config/
// trunc-grow.sh with the workload truncgrow/ (mode grow: this loop without its
// syncs; mode bolt: bbolt's own DB.grow under commits), and trunc-size.sh
// (non-aligned targets); counts in notes/axiom-review/fs-szcrash-evidence.md.
//
// Client: bbolt's DB.grow (db.go: Truncate to a page-aligned size, then Sync,
// before any page past the old end is written); the next generation's
// fileHoldsDef (Proof/go_etcd_io/bbolt/Inv/FileImg.lean) requires whole pages.
func TruncateGrowWholePages(dir string) {
	f, _ := os.Create(dir + "/db")
	f.Truncate(16384)
	f.Sync() // size 16384
	f.Truncate(16384 + 4096*4)
	f.Sync() // DB.grow; crash before this Sync returns
	// crash here; restart:
	fi, _ := os.Stat(dir + "/db")
	if fi.Size()%4096 != 0 {
		panic("torn grow") // excluded since szCrash (now crashSizes); reachable in the model before
	}
}

// Package syncmapcrash: a boot program run at start and after every crash
// (Perennial's crash semantics: the same program, restarted). A durable marker
// file distinguishes the first boot from a restart.
package syncmapcrash

import (
	"os"
	"path/filepath"
	"sync"
)

var M sync.Map

func Main(dir string) {
	marker := filepath.Join(dir, "marker")
	if _, err := os.Stat(marker); err == nil {
		// Restart: the proof may use the previous generation's syncMapOwn
		// (globalAddr M) {"k":1}, kept in an invariant, since syncMapOwn is
		// not indexed by the generation's heap (before the fix of 2026-12-01).
		if _, ok := M.Load("k"); !ok {
			panic("sync.Map lost its contents at the crash")
		}
		return
	}
	M.Store("k", 1)
	if err := os.WriteFile(marker, []byte{1}, 0o644); err != nil {
		panic(err)
	}
}

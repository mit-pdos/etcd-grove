// Package metabackend is the Go evidence that the bootstrap axioms' `#Hmeta` post was false
// (2026-11-29, notes/axiom-review/metabackend-runlock.md): `isMetaBackend` / `metaReadTx`
// (Proof/go_etcd_io/etcd/server/v3/etcdserver/InvCindex.lean, before the fix) gave a persistent
// `{{True}} rt.RUnlock() {{True}}` for the `ReadTx()` of the real `*backend`, so a proof could
// call `be.ReadTx().RUnlock()` with no `RLock`. The real `(*readTx).RUnlock` is `rt.mu.RUnlock()`,
// and an unpaired `RUnlock` is a fatal error (not a recoverable panic): run in a child process.
// The fix's first form was refuted by a second hole, also in lean's text before the fix: the meta
// reads outlived `Close`, and a read after `Close` panics (the stop commit's `readTx.reset()` sets
// `rt.tx = nil`): `TestLockedReadAfterClose`, `TestUnlockedReadAfterClose`.
package metabackend

import (
	"os"
	"os/exec"
	"strings"
	"testing"

	"go.etcd.io/etcd/server/v3/etcdserver/cindex"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
)

func TestUnpairedRUnlockIsFatal(t *testing.T) {
	if os.Getenv("METABACKEND_CHILD") == "1" {
		be, _ := betesting.NewDefaultTmpBackend(t)
		be.ReadTx().RUnlock()
		return
	}
	cmd := exec.Command(os.Args[0], "-test.run=TestUnpairedRUnlockIsFatal")
	cmd.Env = append(os.Environ(), "METABACKEND_CHILD=1")
	out, err := cmd.CombinedOutput()
	if err == nil {
		t.Fatalf("unpaired RUnlock returned normally:\n%s", out)
	}
	if !strings.Contains(string(out), "fatal error: sync: RUnlock of unlocked RWMutex") {
		t.Fatalf("unexpected failure (%v):\n%s", err, out)
	}
	t.Logf("child: %v; fatal error: sync: RUnlock of unlocked RWMutex", err)
}

// The locked read (`ReadConsistentIndex`: RLock, reads, RUnlock) after `Close`.
func TestLockedReadAfterClose(t *testing.T) {
	be, _ := betesting.NewDefaultTmpBackend(t)
	ci := cindex.NewConsistentIndex(be)
	if err := be.Close(); err != nil {
		t.Fatal(err)
	}
	defer func() {
		r := recover()
		if r == nil {
			t.Fatal("ConsistentIndex after Close returned normally")
		}
		t.Logf("ConsistentIndex after Close: panic %v", r)
	}()
	ci.ConsistentIndex()
}

// The unlocked read (`UnsafeReadConsistentIndex`, the post-lock hook's) after `Close`.
func TestUnlockedReadAfterClose(t *testing.T) {
	be, _ := betesting.NewDefaultTmpBackend(t)
	ci := cindex.NewConsistentIndex(be)
	if err := be.Close(); err != nil {
		t.Fatal(err)
	}
	defer func() {
		r := recover()
		if r == nil {
			t.Fatal("UnsafeConsistentIndex after Close returned normally")
		}
		t.Logf("UnsafeConsistentIndex after Close: panic %v", r)
	}()
	ci.UnsafeConsistentIndex()
}

package pbcachetest

// The sequences proto.SizePbExcl.spec and proto.MarshalAppendCachedPb.spec allow, and the one their
// cache-token premise excludes (#37 S3, the cache mode `excl`; draft, branch pb37-cached, 2026-12-02).
// The owner of a frozen message holds its cache token: only it runs UseCachedSize calls on the
// message; other threads hold the frozen message (`roC`) and may read its fields, run proto.Size
// (uncached) and default proto.Marshal.

import (
	"bytes"
	"sync"
	"sync/atomic"
	"testing"
	"unsafe"

	"google.golang.org/protobuf/proto"

	"models.lab/internal/pbdifftest/pb"
)

// staleTree is newTree with a DAG (x is root.Inner's Sub and root.Inners[1]) and stale caches stored
// before freezing: b and x were sized, then written (what the token's `false` state allows: nothing
// known of the caches).
func staleTree() (*pb.Args, []proto.Message) {
	x := &pb.Inner{K: "x", V: 8, Sub: &pb.Inner{K: "leaf"}}
	b := &pb.Inner{K: "b", V: 2, Sub: &pb.Inner{K: "c", V: 3}}
	proto.Size(b)
	proto.Size(x)
	b.K = "b, written after it was sized"
	x.K = "x, written after it was sized"
	a := &pb.Inner{K: "a", V: 1, Sub: b}
	root := &pb.Args{A: 7, Tag: "root", Inner: a, Inners: []*pb.Inner{{K: "d", Sub: x}, x}}
	return root, []proto.Message{root, a, b, b.Sub, root.Inners[0], x, x.Sub}
}

// fresh: every level holds cacheStore of its size (size+1 here; all sizes are small).
func allFresh(t *testing.T, levels []proto.Message) bool {
	t.Helper()
	for _, m := range levels {
		if get(m) != int32(len(wire(t, m))+1) {
			return false
		}
	}
	return true
}

// The allowed sequence: the owner runs proto.Size, then UseCachedSize MarshalAppend, repeatedly
// (SizePbExcl then MarshalAppendCachedPb, the token passed along), while other goroutines read the
// message's fields, run proto.Size and default proto.Marshal on it. Every append returns exactly the
// encoding and nil, in b's array when it fits (same pointer and capacity), else a fresh array with b's
// array untouched; every Size returns the size; after each Size and each append every level is fresh
// (pbCacheFresh); the others' results are always right.
func TestCachedSizeExclusiveOwner(t *testing.T) {
	for iter := 0; iter < 3000; iter++ {
		root, levels := staleTree()
		want := wire(t, root)
		var stop atomic.Bool
		var wg sync.WaitGroup
		var bad atomic.Int64
		for g := 0; g < 3; g++ {
			wg.Add(1)
			go func(g int) {
				defer wg.Done()
				for i := 0; !stop.Load(); i++ {
					switch (g + i) % 3 {
					case 0: // a field reader
						if root.GetInner().GetSub().GetK() != "b, written after it was sized" ||
							root.GetInners()[1].GetV() != 8 {
							bad.Add(1)
						}
					case 1:
						if proto.Size(root) != len(want) {
							bad.Add(1)
						}
					case 2:
						if out, err := proto.Marshal(root); err != nil || !bytes.Equal(out, want) {
							bad.Add(1)
						}
					}
				}
			}(g)
		}
		for round := 0; round < 4; round++ {
			if round%2 == 0 { // Size is needed once; doing it again is allowed too
				if n := proto.Size(root); n != len(want) {
					t.Fatalf("iter %d: Size = %d, want %d", iter, n, len(want))
				}
				if !allFresh(t, levels) {
					t.Fatalf("iter %d round %d: a level not fresh after Size", iter, round)
				}
			}
			prefix := []byte{0xaa, 0xbb}
			capacity := len(prefix) + len(want) + (round%2)*7 - (round/2)*(len(want)) // fits, fits, too small, ...
			if capacity < len(prefix) {
				capacity = len(prefix)
			}
			buf := make([]byte, len(prefix), capacity)
			copy(buf, prefix)
			full := buf[:cap(buf)]
			before := append([]byte(nil), full...)
			out, err := cached.MarshalAppend(buf, root)
			if err != nil || !bytes.Equal(out, append(append([]byte(nil), prefix...), want...)) {
				t.Fatalf("iter %d round %d: cached MarshalAppend = %x, %v", iter, round, out, err)
			}
			fits := len(prefix)+len(want) <= cap(buf)
			inPlace := cap(out) == cap(buf) && unsafe.SliceData(out) == unsafe.SliceData(buf)
			switch {
			case fits && !inPlace:
				t.Fatalf("iter %d round %d: fits but not in place", iter, round)
			case !fits && (unsafe.SliceData(out) == unsafe.SliceData(buf) || !bytes.Equal(full, before)):
				t.Fatalf("iter %d round %d: does not fit, but b's array was used or written", iter, round)
			}
			if !allFresh(t, levels) {
				t.Fatalf("iter %d round %d: a level not fresh after the cached append", iter, round)
			}
		}
		stop.Store(true)
		wg.Wait()
		if n := bad.Load(); n != 0 {
			t.Fatalf("iter %d: %d wrong results from the other goroutines", iter, n)
		}
	}
}

// The excluded case, deterministically: another thread runs a UseCachedSize Size of the message
// (which needs the token: neither spec offers it on `roC` alone) concurrently with the owner's Size.
// The schedule of TestConcurrentDefaultMarshalOverStaleChild: the other thread reads b's stale cache
// before the owner's Size refreshes it, and stores the a-cache derived from it after that Size returns
// (internal/impl/encode.go:60, 128). Emulated: run its cached Size first, keep the value it stored in
// a, let the owner Size, then perform that late store. The owner's cached MarshalAppend then fails
// with a size mismatch and a nil slice: the post pbCacheFresh of SizePbExcl would be false without
// the token.
func TestCachedSizeConcurrentStaleExcluded(t *testing.T) {
	root, levels := staleTree()
	a := levels[1]
	cached.Size(root) // the other thread's walk, reading b's stale cache
	late := get(a)
	if late == int32(len(wire(t, a))+1) {
		t.Fatalf("a's stale-derived cache %d equals the fresh one", late)
	}
	if n := proto.Size(root); n != len(wire(t, root)) { // the owner's Size: every level fresh
		t.Fatalf("Size = %d", n)
	}
	set(a, late) // the other thread's store into a, after the owner's Size returned
	out, err := cached.MarshalAppend([]byte{1, 2, 3}, root)
	if !isMismatch(err) || out != nil {
		t.Fatalf("cached MarshalAppend after the late store = %x, %v; want nil and a size mismatch", out, err)
	}
}

// The same race, really concurrent (non-asserting, as TestConcurrentDefaultMarshalOverStaleChild):
// the owner's Size then cached MarshalAppend against another goroutine's UseCachedSize Size. Every
// outcome is the right bytes or a size mismatch; the count of mismatches is logged.
func TestCachedSizeConcurrentStaleRace(t *testing.T) {
	mismatches := 0
	const n = 20000
	for i := 0; i < n; i++ {
		root, _ := staleTree()
		want := wire(t, root)
		var wg sync.WaitGroup
		var out []byte
		var err error
		wg.Add(2)
		go func() { defer wg.Done(); proto.Size(root); out, err = cached.MarshalAppend(nil, root) }()
		go func() { defer wg.Done(); cached.Size(root) }()
		wg.Wait()
		switch {
		case isMismatch(err) && out == nil:
			mismatches++
		case err != nil || !bytes.Equal(out, want):
			t.Fatalf("iteration %d: %x, %v; want %x or a size mismatch", i, out, err, want)
		}
	}
	t.Logf("Size then cached MarshalAppend failed with a size mismatch in %d of %d races", mismatches, n)
}

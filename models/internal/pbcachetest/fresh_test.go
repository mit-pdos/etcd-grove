package pbcachetest

// The sequences proto.SizePbFresh.spec and proto.MarshalAppendCachedPb.spec allow, and the one their
// freshness premise excludes (#37 S3; draft, branch pb37-cached, design (B), 2026-12-02). Any thread
// holding a frozen message (`roC`) may read its fields, run proto.Size and default proto.Marshal; a
// thread may run a UseCachedSize MarshalAppend of a root once a proto.Size of that root has returned
// (in any thread: the witness `pbCacheFresh` is persistent).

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
// before freezing: b and x were sized, then written (a frozen message's caches may hold anything).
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

// sharedRoots: two frozen roots sharing the sub-message x (root1.Inner and root2.Inners[0]; x also
// sits twice in root1), x and one level of each root holding caches stored before freezing.
func sharedRoots() (r1, r2 *pb.Args, levels1, levels2 []proto.Message) {
	x := &pb.Inner{K: "x", V: 8, Sub: &pb.Inner{K: "leaf"}}
	proto.Size(x)
	x.K = "x, written after it was sized"
	b := &pb.Inner{K: "b", Sub: &pb.Inner{K: "c"}}
	proto.Size(b)
	b.K = "b, written after it was sized"
	r1 = &pb.Args{A: 1, Tag: "root1", Inner: x, Inners: []*pb.Inner{b, x}}
	r2 = &pb.Args{A: 2, Tag: "root2", Inners: []*pb.Inner{x, {K: "e"}}}
	return r1, r2, []proto.Message{r1, x, x.Sub, b, b.Sub}, []proto.Message{r2, x, x.Sub, r2.Inners[1]}
}

// checkAppend runs the cached MarshalAppend into a buffer of the given capacity after a 2-byte prefix,
// and checks MarshalAppendCachedPb's post: the bytes, nil, in b's array iff it fits, else b's array
// untouched.
func checkAppend(m proto.Message, want []byte, capacity int) string {
	prefix := []byte{0xaa, 0xbb}
	if capacity < len(prefix) {
		capacity = len(prefix)
	}
	buf := make([]byte, len(prefix), capacity)
	copy(buf, prefix)
	full := buf[:cap(buf)]
	before := append([]byte(nil), full...)
	out, err := cached.MarshalAppend(buf, m)
	if err != nil || !bytes.Equal(out, append(append([]byte(nil), prefix...), want...)) {
		return "wrong bytes or an error: " + fmtErr(err)
	}
	fits := len(prefix)+len(want) <= cap(buf)
	inPlace := cap(out) == cap(buf) && unsafe.SliceData(out) == unsafe.SliceData(buf)
	switch {
	case fits && !inPlace:
		return "fits but not in place"
	case !fits && (unsafe.SliceData(out) == unsafe.SliceData(buf) || !bytes.Equal(full, before)):
		return "does not fit, but b's array was used or written"
	}
	return ""
}

func fmtErr(err error) string {
	if err == nil {
		return "nil"
	}
	return err.Error()
}

// The allowed sequences: two roots sharing a sub-message (with caches stored before freezing); for each
// root, two goroutines each run proto.Size of it and then UseCachedSize MarshalAppends and Marshals of it, repeatedly
// (one root's cached appends overlap the other root's Size, which refreshes the shared x); meanwhile
// other goroutines read fields and run proto.Size and default proto.Marshal of both roots. Every result
// is right (MarshalAppendCachedPb's post, buffers that fit and that do not), and after each Size every
// level of its root is fresh, and stays so through the rest (SizePbFresh's persistent post).
func TestCachedSizeFreshWitness(t *testing.T) {
	for iter := 0; iter < 2000; iter++ {
		r1, r2, l1, l2 := sharedRoots()
		w1, w2 := wire(t, r1), wire(t, r2)
		var stop atomic.Bool
		var others, owners sync.WaitGroup
		var bad atomic.Int64
		var msg atomic.Value
		fail := func(s string) { bad.Add(1); msg.Store(s) }
		for g := 0; g < 3; g++ {
			others.Add(1)
			go func(g int) {
				defer others.Done()
				for i := 0; !stop.Load(); i++ {
					r, w := r1, w1
					if i%2 == 1 {
						r, w = r2, w2
					}
					switch (g + i) % 3 {
					case 0:
						if r1.GetInner().GetK() != "x, written after it was sized" || r2.GetInners()[1].GetK() != "e" {
							fail("field read")
						}
					case 1:
						if proto.Size(r) != len(w) {
							fail("Size")
						}
					case 2:
						if out, err := proto.Marshal(r); err != nil || !bytes.Equal(out, w) {
							fail("default Marshal")
						}
					}
				}
			}(g)
		}
		for k := 0; k < 4; k++ {
			r, w, levels := r1, w1, l1
			if k%2 == 1 {
				r, w, levels = r2, w2, l2
			}
			owners.Add(1)
			go func(k int) {
				defer owners.Done()
				if proto.Size(r) != len(w) {
					fail("owner Size")
				}
				for _, m := range levels {
					if get(m) != int32(len(wire(t, m))+1) {
						fail("a level not fresh after Size")
					}
				}
				for round := 0; round < 4; round++ {
					c := 2 + len(w) + 3*(round%2)
					if round >= 2 {
						c = 2 + len(w)/2
					}
					if s := checkAppend(r, w, c); s != "" {
						fail("cached MarshalAppend: " + s)
					}
					// MarshalCachedPb: grpc's codecV2 below its pooling threshold.
					if out, err := cached.Marshal(r); err != nil || !bytes.Equal(out, w) || out == nil {
						fail("cached Marshal")
					}
					for _, m := range levels {
						if get(m) != int32(len(wire(t, m))+1) {
							fail("a level not fresh after a cached append")
						}
					}
				}
			}(k)
		}
		owners.Wait()
		stop.Store(true)
		others.Wait()
		if n := bad.Load(); n != 0 {
			t.Fatalf("iter %d: %d failures, e.g. %v", iter, n, msg.Load())
		}
	}
}

// The excluded case, deterministically: another thread runs a UseCachedSize Size of the message
// on `roC` alone (no spec offers it: it would read levels not yet refreshed) concurrently with a Size.
// The schedule of TestConcurrentDefaultMarshalOverStaleChild: the other thread reads b's stale cache
// before the Size refreshes it, and stores the a-cache derived from it after that Size returns
// (internal/impl/encode.go:60, 128). Emulated: run its cached Size first, keep the value it stored in
// a, let the Size run, then perform that late store. A cached MarshalAppend then fails with a size
// mismatch and a nil slice: SizePbFresh's post would be false if such a call were offered.
func TestCachedSizeConcurrentStaleExcluded(t *testing.T) {
	root, levels := staleTree()
	a := levels[1]
	cached.Size(root) // the other thread's walk, reading b's stale cache
	late := get(a)
	if late == int32(len(wire(t, a))+1) {
		t.Fatalf("a's stale-derived cache %d equals the fresh one", late)
	}
	if n := proto.Size(root); n != len(wire(t, root)) { // the Size: every level fresh
		t.Fatalf("Size = %d", n)
	}
	set(a, late) // the other thread's store into a, after the Size returned
	out, err := cached.MarshalAppend([]byte{1, 2, 3}, root)
	if !isMismatch(err) || out != nil {
		t.Fatalf("cached MarshalAppend after the late store = %x, %v; want nil and a size mismatch", out, err)
	}
}

// The same race, really concurrent (non-asserting, as TestConcurrentDefaultMarshalOverStaleChild):
// Size then cached MarshalAppend against another goroutine's UseCachedSize Size (the call no spec
// offers). Every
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

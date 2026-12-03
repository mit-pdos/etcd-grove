package pbcachetest

// Shared levels (#37 S3, design (B); from the second axiom review of the freshness witness,
// 2026-12-02): PbCacheFresh.lean's global argument where a level is shared by several frozen roots at
// different depths and through two paths in one root, beyond fresh_test.go. Three frozen roots share x
// (at different depths) and x.Sub = y; x and y and a private level of each root hold caches stored
// before freezing. Alongside:
//   - an owned, non-frozen parent P (pointing at x) whose owner keeps writing P's own fields and then
//     sends it the way grpc's codecV2 does (proto.Size, then a UseCachedSize Marshal below 1 KiB or
//     MarshalAppend into a size-capacity buffer: models/grpc/encoding/proto/proto.go:43-80);
//   - a shallow struct copy C of r1 (it shares every sub-level with r1, its own cache copied from
//     r1's), written at its top level (stale), whose owner runs default Marshal and the codecV2 shape;
//   - other goroutines running Size and default Marshal of every frozen root;
//   - witness holders of r1, r2, r3 (Size, then cached Marshal/MarshalAppend repeatedly; r3 is above
//     the pooling threshold);
//   - a monitor that, once a root's first Size has returned, checks continuously that every level of
//     that root holds size+1 (SizePbFresh's persistent post, observed at arbitrary times).

import (
	"bytes"
	"sync"
	"sync/atomic"
	"testing"

	"google.golang.org/protobuf/proto"

	"models.lab/internal/pbdifftest/pb"
)

func codecV2Shape(m proto.Message) ([]byte, error) {
	size := proto.Size(m)
	if size < 1024 {
		return cached.Marshal(m)
	}
	buf := make([]byte, 0, size)
	return cached.MarshalAppend(buf, m)
}

// See the file header.
func TestCachedSizeSharedLevels(t *testing.T) {
	var checks, sends, copies atomic.Int64
	defer func() {
		t.Logf("monitor level checks %d, codecV2 sends of P %d, copy marshals %d", checks.Load(), sends.Load(), copies.Load())
	}()
	big := string(bytes.Repeat([]byte{'z'}, 1500)) // r3 above codecV2's pooling threshold
	for iter := 0; iter < 300; iter++ {            // 1500 in the review's run (3.13M monitor checks)
		y := &pb.Inner{K: "y", V: 9}
		proto.Size(y)
		y.K = "y, written after it was sized"
		x := &pb.Inner{K: "x", V: 8, Sub: y}
		proto.Size(x)
		x.K = "x, written after it was sized"
		p1 := &pb.Inner{K: "p1", Sub: &pb.Inner{K: "q1"}}
		proto.Size(p1)
		p1.V = 77
		p3 := &pb.Inner{K: "p3", Sub: x}
		proto.Size(p3)
		p3.K = big
		r1 := &pb.Args{A: 1, Tag: "r1", Inner: x, Inners: []*pb.Inner{p1, x}}
		r2 := &pb.Args{A: 2, Tag: "r2", Inner: &pb.Inner{K: "w", Sub: x}, Inners: []*pb.Inner{y}}
		r3 := &pb.Args{A: 3, Tag: "r3", Inners: []*pb.Inner{p3, {K: "e", Sub: y}}}
		levels := map[*pb.Args][]proto.Message{
			r1: {r1, x, y, p1, p1.Sub},
			r2: {r2, r2.Inner, x, y},
			r3: {r3, p3, x, y, r3.Inners[1]},
		}
		roots := []*pb.Args{r1, r2, r3}
		wires := map[*pb.Args][]byte{}
		lw := map[proto.Message]int32{}
		for _, r := range roots {
			wires[r] = wire(t, r)
			for _, m := range levels[r] {
				lw[m] = int32(len(wire(t, m)) + 1)
			}
		}
		// A shallow copy of r1, made before the goroutines start; its top level then written.
		proto.Size(r1)
		// What `c := *r1` does to the fields Marshal reads and to the cache (go vet refuses the struct
		// copy itself: protoimpl.MessageState holds a lock).
		c := &pb.Args{A: r1.A, Tag: r1.Tag, Inner: r1.Inner, Inners: r1.Inners}
		set(c, get(r1))
		c.Tag = "copy, written after the copy"
		// Make x's, y's and r1's caches stale again (before any goroutine starts: before freezing).
		set(x, 3)
		set(y, 2)
		set(r1, 5)
		cw := wire(t, c)
		P := &pb.Args{A: 100, Tag: "P", Inner: x}

		var stop atomic.Bool
		var wg, holders sync.WaitGroup
		var bad atomic.Int64
		var msg atomic.Value
		fail := func(s string) { bad.Add(1); msg.Store(s) }
		var sized [3]atomic.Bool

		// Other threads: Size and default Marshal of the frozen roots (any holder of roC).
		for g := 0; g < 2; g++ {
			wg.Add(1)
			go func(g int) {
				defer wg.Done()
				for i := 0; !stop.Load(); i++ {
					r := roots[(g+i)%3]
					if i%2 == 0 {
						if proto.Size(r) != len(wires[r]) {
							fail("Size")
						}
					} else if out, err := proto.Marshal(r); err != nil || !bytes.Equal(out, wires[r]) {
						fail("default Marshal")
					}
				}
			}(g)
		}
		// The owner of P: write P's own fields, then send it as codecV2 does.
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; !stop.Load(); i++ {
				P.A = int64(i)
				P.Tag = string(bytes.Repeat([]byte{'p'}, i%7))
				want, _ := proto.MarshalOptions{}.Marshal(P)
				sends.Add(1)
				out, err := codecV2Shape(P)
				if err != nil || !bytes.Equal(out, want) {
					fail("codecV2 of the owned parent: " + fmtErr(err))
				}
			}
		}()
		// The owner of the stale copy C: default Marshal and the codecV2 shape.
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; !stop.Load(); i++ {
				var out []byte
				var err error
				if i%2 == 0 {
					out, err = proto.Marshal(c)
				} else {
					out, err = codecV2Shape(c)
				}
				copies.Add(1)
				if err != nil || !bytes.Equal(out, cw) {
					fail("the copy: " + fmtErr(err))
				}
			}
		}()
		// The monitor: once a root's Size has returned, every level of it is fresh, at every check.
		wg.Add(1)
		go func() {
			defer wg.Done()
			for !stop.Load() {
				for k, r := range roots {
					if !sized[k].Load() {
						continue
					}
					for _, m := range levels[r] {
						checks.Add(1)
						if get(m) != lw[m] {
							fail("monitor: a level of a sized root is not fresh")
						}
					}
				}
			}
		}()
		// Witness holders.
		for k := 0; k < 6; k++ {
			holders.Add(1)
			go func(k int) {
				defer holders.Done()
				r := roots[k%3]
				if proto.Size(r) != len(wires[r]) {
					fail("holder Size")
				}
				sized[k%3].Store(true)
				for round := 0; round < 40; round++ {
					w := wires[r]
					if s := checkAppend(r, w, 2+len(w)+round%2); s != "" {
						fail("cached MarshalAppend: " + s)
					}
					if s := checkAppend(r, w, 1+len(w)/2); s != "" {
						fail("cached MarshalAppend (grows): " + s)
					}
					if out, err := cached.Marshal(r); err != nil || !bytes.Equal(out, w) {
						fail("cached Marshal: " + fmtErr(err))
					}
				}
			}(k)
		}
		holders.Wait()
		stop.Store(true)
		wg.Wait()
		if n := bad.Load(); n != 0 {
			t.Fatalf("iter %d: %d failures, e.g. %v", iter, n, msg.Load())
		}
	}
}

// Control: the same structure, but a cached call on r1 WITHOUT r1's Size having returned anywhere
// (what the witness excludes) fails on the stale shared x: the test checks the premise is load-bearing.
func TestCachedSharedNoWitnessFails(t *testing.T) {
	y := &pb.Inner{K: "y", V: 9}
	proto.Size(y)
	y.K = "y, written after it was sized"
	x := &pb.Inner{K: "x", V: 8, Sub: y}
	r1 := &pb.Args{A: 1, Tag: "r1", Inner: x}
	out, err := cached.Marshal(r1)
	if err == nil || out != nil || !isMismatch(err) {
		t.Fatalf("cached Marshal without the witness = %x, %v; want a size mismatch", out, err)
	}
}

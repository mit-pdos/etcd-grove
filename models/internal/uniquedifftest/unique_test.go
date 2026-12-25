package uniquedifftest

import (
	"errors"
	"math"
	"net"
	"net/netip"
	"runtime"
	"sync"
	"sync/atomic"
	"testing"
	"unique"
)

type key struct {
	s string
	v any
}

// Two handles are equal exactly if the values are.
func TestEquality(t *testing.T) {
	if unique.Make("a") != unique.Make(string([]byte{'a'})) || unique.Make("a") == unique.Make("b") {
		t.Error("strings")
	}
	if unique.Make(key{"x", 1}) != unique.Make(key{"x", 1}) {
		t.Error("equal structs with an interface field")
	}
	if unique.Make(key{"x", 1}) == unique.Make(key{"x", int64(1)}) {
		t.Error("interface fields of different types")
	}
	if unique.Make[any](1) == unique.Make[any](int64(1)) {
		t.Error("interfaces of different types")
	}
	// the same values under the types any and int: two maps
	if unique.Make[any](1).Value() != any(unique.Make(1).Value()) || unique.Make[any](1) != unique.Make[any](1) {
		t.Error("an interface type and its value's type")
	}
	if unique.Make(math.NaN()) == unique.Make(math.NaN()) {
		t.Error("NaN equals nothing")
	}
	if unique.Make(0.0) != unique.Make(math.Copysign(0, -1)) {
		t.Error("0 == -0")
	}
	if unique.Make(struct{}{}) != unique.Make(struct{}{}) {
		t.Error("a zero-size type")
	}
}

func TestValue(t *testing.T) {
	if v := unique.Make(key{"q", 2}).Value(); v != (key{"q", 2}) {
		t.Error(v)
	}
}

// net/netip and net over the package.
func TestNet(t *testing.T) {
	for s, ok := range map[string]bool{"10.0.0.1": true, "10.0.0.01": false, "256.0.0.1": false, "fe80::1%x": false,
		"::1": true, "": false, "localhost": false} {
		if (net.ParseIP(s) != nil) != ok {
			t.Error(s)
		}
	}
	if z := netip.MustParseAddr("fe80::1%x").Zone(); z != "x" {
		t.Error(z)
	}
	if netip.MustParseAddr("fe80::1%x") != netip.MustParseAddr("fe80::1%x") {
		t.Error("equal addresses with a zone")
	}
}

func TestConcurrent(t *testing.T) {
	var wg sync.WaitGroup
	for range 8 {
		wg.Go(func() {
			for j := range 1000 {
				if unique.Make(j) != unique.Make(j) || unique.Make(j).Value() != j {
					t.Error(j)
				}
			}
		})
	}
	wg.Wait()
}

// A value with no hash panics, and the package still works after.
func TestUnhashable(t *testing.T) {
	func() {
		defer func() {
			e, ok := recover().(error)
			if !ok || e.Error() != "runtime error: hash of unhashable type []int" {
				t.Errorf("panic: %v", e)
			}
		}()
		unique.Make[any]([]int{1})
	}()
	if unique.Make("after").Value() != "after" {
		t.Error("after a panic")
	}
}

// Signed zeros are equal inside a composite too, and a handle keeps the first value made while it is held.
func TestSignedZero(t *testing.T) {
	type pt struct{ x, y float64 }
	neg := math.Copysign(0, -1)
	a, b := unique.Make([2]float64{0, 1}), unique.Make([2]float64{neg, 1})
	if a != b || math.Signbit(b.Value()[0]) {
		t.Error("array")
	}
	c, d := unique.Make(pt{neg, 1}), unique.Make(pt{0, 1})
	if c != d || !math.Signbit(d.Value().x) {
		t.Error("struct")
	}
	runtime.KeepAlive(a)
	runtime.KeepAlive(c)
}

// Handles of a zero-size type are equal as interfaces and as map keys, and so are handles of an interface holding its value.
func TestZeroSize(t *testing.T) {
	m := map[any]bool{}
	for range 3 {
		m[unique.Make(struct{}{})] = true
		m[unique.Make([0]int{})] = true
	}
	if len(m) != 2 {
		t.Error(len(m))
	}
	if unique.Make[any](struct{}{}) != unique.Make[any](struct{}{}) {
		t.Error("in an interface")
	}
}

// A handle stays canonical while handles of equal values of other types are made.
func TestInterleavedTypes(t *testing.T) {
	type myInt int
	h, i, m := unique.Make[any](1), unique.Make(1), unique.Make(myInt(1))
	if h != unique.Make[any](1) || i != unique.Make(1) || m != unique.Make(myInt(1)) || h != unique.Make[any](1) {
		t.Error("a handle was replaced by another type's")
	}
}

// Two interface types with the same printed name are two types.
func TestSameNamedInterfaces(t *testing.T) {
	e := errors.New("x")
	f := func() any { type I interface{ Error() string }; return unique.Make[I](e) }
	g := func() any { type I interface{ Error() string }; return unique.Make[I](e) }
	a, b := f(), g()
	if a == b || a != f() || b != g() {
		t.Error("types of the same name confused")
	}
}

// Goroutines that make the same new value at the same moment get the same handle.
func TestConcurrentSameNew(t *testing.T) {
	const n, rounds = 8, 1000
	var hs [n]unique.Handle[key]
	var at atomic.Int64 // spin barrier: a WaitGroup lets the goroutines start too far apart
	wait := func(k int64) {
		at.Add(1)
		for at.Load() < k*n {
			runtime.Gosched()
		}
	}
	var wg sync.WaitGroup
	for g := range n {
		wg.Go(func() {
			for r := range int64(rounds) {
				wait(3*r + 1)
				hs[g] = unique.Make(key{"new", r})
				wait(3*r + 2)
				if hs[g] != hs[0] {
					t.Errorf("round %d: goroutine %d has another handle", r, g)
				}
				wait(3*r + 3) // everybody has read hs before it is written again
			}
		})
	}
	wg.Wait()
}

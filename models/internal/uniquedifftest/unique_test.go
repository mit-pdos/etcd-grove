package uniquedifftest

import (
	"math"
	"net"
	"net/netip"
	"sync"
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
			if recover() == nil {
				t.Error("no panic")
			}
		}()
		unique.Make[any]([]int{1})
	}()
	if unique.Make("after").Value() != "after" {
		t.Error("after a panic")
	}
}

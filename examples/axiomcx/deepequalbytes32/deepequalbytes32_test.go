// Package deepequalbytes32 checks reflect.DeepEqual on the byte slices in
// Proof/reflect/DeepEqualBytes32.lean. The oracle checks the returned bit
// too, although the restore proof accepts either outcome.
package deepequalbytes32

import (
	"reflect"
	"testing"
)

// Use an element loop independent of the bytealg.Equal path in reflect.
func equal(a, b []byte) bool {
	if (a == nil) != (b == nil) || len(a) != len(b) {
		return false
	}
	for i, x := range a {
		if x != b[i] {
			return false
		}
	}
	return true
}

// Check both argument orders and the complete backing arrays, including
// bytes outside the views. The two views may share all or part of an array.
func check(t *testing.T, a, b []byte, arrays ...[]byte) {
	t.Helper()
	before := make([][]byte, len(arrays))
	for i, buf := range arrays {
		before[i] = append([]byte(nil), buf...)
	}
	want := equal(a, b)
	for range 2 {
		if got := reflect.DeepEqual(a, b); got != want {
			t.Fatalf("DeepEqual(%x, %x) = %v, want %v (caps %d, %d)", a, b, got, want, cap(a), cap(b))
		}
		for i, buf := range arrays {
			if !equal(buf, before[i]) {
				t.Fatalf("comparison changed backing array %d", i)
			}
		}
		a, b = b, a
	}
}

// Controls outside the contract distinguish a typed nil slice from a
// non-nil empty slice even though both have length zero.
func TestBoundaryControls(t *testing.T) {
	buf := make([]byte, 33)
	check(t, nil, nil)
	check(t, nil, []byte{})
	check(t, nil, buf[:0], buf)
	check(t, []byte{}, buf[1:1], buf)
	check(t, buf[:31], buf[:32], buf)
	check(t, buf[:32], buf[:33], buf)
}

func TestBytes32(t *testing.T) {
	// Restore compares a 32-byte read buffer with a separate 32-byte
	// result. A short read can leave a zero-filled suffix in the buffer.
	var a, b [32]byte
	for n := 0; n <= len(a); n++ {
		for i := range a {
			b[i] = byte(i + 1)
		}
		clear(a[:])
		copy(a[:n], b[:n])
		check(t, a[:], b[:], a[:], b[:])
	}
	for i := range b {
		b[i] ^= 0xff
		check(t, a[:], b[:], a[:], b[:])
		b[i] ^= 0xff
	}
}

func TestAliasesAndCapacity(t *testing.T) {
	var buf [96]byte
	for start := 0; start < 16; start++ {
		// Identical starts with different capacities, every overlap,
		// adjacent disjoint views and disjoint views separated by a gap.
		for delta := 0; delta <= 33; delta++ {
			clear(buf[:])
			left := buf[start : start+32 : start+32]
			right := buf[start+delta : start+delta+32]
			check(t, left, left, buf[:])
			check(t, left, right, buf[:])
			for i := range buf {
				buf[i] = byte(i)
			}
			check(t, left, right, buf[:])
		}
	}
}

// The contract provides no ownership of the spare capacity. Under -race,
// write just outside each input while the visible bytes stay immutable.
func TestOnlyVisibleBytes(t *testing.T) {
	var a, b [64]byte
	done := make(chan struct{})
	go func() {
		defer close(done)
		for i := range 10000 {
			a[0], b[0], a[33], b[33] = byte(i), byte(i), byte(i), byte(i)
		}
	}()
	for range 10000 {
		if !reflect.DeepEqual(a[1:33], b[1:33]) {
			t.Fatal("equal visible bytes compared unequal")
		}
	}
	<-done
}

// Package syncmap is the evidence for the sync.Map trust-boundary axioms of the main tree
// (Proof/sync/MapDefs.lean: syncMap_own_zero; Proof/sync/Map__{Load,Store,Delete}.lean:
// sync.Map.{Load,Store,Delete}.wp_proof; quepaxa-plain plan §9 axioms 14-17, 2026-12-01).
//
// The claims, for string keys: a zero Map is empty; Load returns the stored value and true, or nil
// and false; Store sets the value (any interface value, nil included); Delete removes the key (a
// no-op if absent); none panics; and, used concurrently under -race, the race detector reports
// nothing, a goroutine reads its own keys back as its last write, and a read of another's key sees a
// value that goroutine wrote (consequences of each operation taking effect atomically).
//
//	GOTOOLCHAIN=go1.27.3 go test ./stdlib/syncmap/
//	GOTOOLCHAIN=go1.27.3 go test -race ./stdlib/syncmap/
package syncmap

import (
	"math/rand"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
)

// TestZeroEmpty: a zero Map (a variable, and a zeroed struct's field) holds no key (syncMap_own_zero).
func TestZeroEmpty(t *testing.T) {
	var m sync.Map
	for _, k := range []string{"", "a", "Epoch1", "1.2"} {
		if v, ok := m.Load(k); ok || v != nil {
			t.Fatalf("zero map: Load(%q) = %v, %v", k, v, ok)
		}
	}
	type store struct{ batches sync.Map }
	s := new(store)
	if v, ok := s.batches.Load("x"); ok || v != nil {
		t.Fatalf("zeroed field: Load = %v, %v", v, ok)
	}
	n := 0
	m.Range(func(any, any) bool { n++; return true })
	if n != 0 {
		t.Fatalf("zero map has %d entries", n)
	}
}

// TestSequential: random Load/Store/Delete of string keys against a Go map (the model M).
func TestSequential(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	var m sync.Map
	model := map[string]any{}
	keys := []string{"", "a", "b", "ab", "1.1", "1.2", "Epoch1,2,3"}
	vals := []any{nil, 0, "v", []byte("x"), map[int]int{}, (*int)(nil), struct{}{}}
	for i := 0; i < 200000; i++ {
		k := keys[r.Intn(len(keys))]
		switch r.Intn(3) {
		case 0:
			v, ok := m.Load(k)
			mv, mok := model[k]
			if ok != mok || !same(v, mv) {
				t.Fatalf("step %d: Load(%q) = %v, %v; model %v, %v", i, k, v, ok, mv, mok)
			}
		case 1:
			v := vals[r.Intn(len(vals))]
			m.Store(k, v) // a non-comparable value ([]byte, map) is stored, never compared
			model[k] = v
		case 2:
			m.Delete(k)
			delete(model, k)
		}
	}
}

// same compares stored values by identity of their dynamic value where Go's == would panic.
func same(a, b any) bool {
	switch x := a.(type) {
	case []byte:
		y, ok := b.([]byte)
		return ok && len(x) == len(y) && (len(x) == 0 || &x[0] == &y[0])
	case map[int]int:
		y, ok := b.(map[int]int)
		return ok && (x == nil) == (y == nil)
	}
	return a == b
}

// TestConcurrent: goroutines each own a set of keys and also read every key; a writer's own keys
// always read back as its last write (no lost or reordered write), and a key another goroutine
// writes only ever reads as one of the values it wrote, or absent before its first write.
func TestConcurrent(t *testing.T) {
	const workers, ops = 8, 20000
	var m sync.Map
	var wg sync.WaitGroup
	var bad atomic.Int64
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			r := rand.New(rand.NewSource(int64(w)))
			last := map[string]string{}
			for i := 0; i < ops; i++ {
				own := "w" + strconv.Itoa(w) + "-" + strconv.Itoa(r.Intn(4))
				switch r.Intn(4) {
				case 0:
					v := strconv.Itoa(w) + ":" + strconv.Itoa(i)
					m.Store(own, v)
					last[own] = v
				case 1:
					m.Delete(own)
					delete(last, own)
				case 2:
					v, ok := m.Load(own)
					lv, lok := last[own]
					if ok != lok || (ok && v.(string) != lv) {
						bad.Add(1)
					}
				case 3:
					other := r.Intn(workers)
					k := "w" + strconv.Itoa(other) + "-" + strconv.Itoa(r.Intn(4))
					if v, ok := m.Load(k); ok {
						s := v.(string)
						if s[:len(strconv.Itoa(other))+1] != strconv.Itoa(other)+":" {
							bad.Add(1)
						}
					}
				}
			}
		}(w)
	}
	wg.Wait()
	if n := bad.Load(); n != 0 {
		t.Fatalf("%d reads disagreed with an atomic map", n)
	}
}

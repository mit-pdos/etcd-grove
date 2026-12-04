// Package syncmapfixed is the Go evidence of the 2026-12-04 fresh review of the sync.Map trust
// boundary (notes/axiom-review/syncmap-fixed-review.md): Proof/sync/MapDefs.lean (syncMapOwn,
// syncMapHtm_tp, syncMapHtm_ivt, syncMapOwn_timeless, syncMap_own_zero) and
// Proof/sync/Map__{Load,Store,Delete}.lean.
//
// Each test checks one claim the axioms make, or one Go behaviour an attack tried to exploit. None
// of them finds a counterexample: the behaviours the model would get wrong (a copy of a used map
// shares its trie, a zero store empties a used map, an unhashable key panics, a named string type
// is a different key) are each excluded by the axioms (the points-to is consumed by
// syncMap_own_zero; the specs take only string keys strKey k).
//
//	GOTOOLCHAIN=go1.27.3 go test -count=1 .
//	GOTOOLCHAIN=go1.27.3 go test -count=1 -race .
package syncmapfixed

import (
	"os"
	"os/exec"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
)

// T is a type whose typed nil pointer is a non-nil interface value.
type T struct{ x int }

// TestNilAndTypedNilValues: Store(k, v) for v = nil and v = (*T)(nil), (error)(nil): Load returns
// exactly the interface value stored and true (spec: (M[k], true); interface.nil only when the
// stored value is the nil interface). Delete then makes it absent: (nil, false).
func TestNilAndTypedNilValues(t *testing.T) {
	var m sync.Map
	var e error
	m.Store("nil", nil)
	m.Store("enil", e)
	m.Store("tnil", (*T)(nil))
	if v, ok := m.Load("nil"); !ok || v != nil {
		t.Fatalf("nil: %v %v", v, ok)
	}
	if v, ok := m.Load("enil"); !ok || v != nil {
		t.Fatalf("error(nil): %v %v", v, ok)
	}
	v, ok := m.Load("tnil")
	if !ok || v == nil {
		t.Fatalf("typed nil: %v %v", v, ok)
	}
	if p, isT := v.(*T); !isT || p != nil {
		t.Fatalf("typed nil came back as %T %v", v, v)
	}
	m.Delete("tnil")
	m.Delete("tnil") // a no-op on an absent key
	if v, ok := m.Load("tnil"); ok || v != nil {
		t.Fatalf("after Delete: %v %v", v, ok)
	}
}

// S is a named string type: any(S("a")) and any("a") are different keys in Go. The specs only
// describe strKey k = any(string(k)); a translated any(S(k)) carries S's type, not go.string.
type S string

func TestNamedStringIsAnotherKey(t *testing.T) {
	var m sync.Map
	m.Store("a", 1)
	if _, ok := m.Load(S("a")); ok {
		t.Fatalf("S(\"a\") found the string key")
	}
	m.Store(S("a"), 2)
	if v, _ := m.Load("a"); v != 1 {
		t.Fatalf("string key overwritten by S key: %v", v)
	}
	// Equal byte strings built differently are one key.
	b := []byte{'a'}
	if v, ok := m.Load(string(b)); !ok || v != 1 {
		t.Fatalf("string([]byte) key: %v %v", v, ok)
	}
}

// TestUnhashableKeyPanics: why the specs take string keys only. A key whose dynamic type is not
// hashable panics in the hasher (any spec over arbitrary keys would be false).
func TestUnhashableKeyPanics(t *testing.T) {
	var m sync.Map
	for _, f := range []func(){
		func() { m.Load([]int{1}) },
		func() { m.Store([]int{1}, 1) },
		func() { m.Delete(map[int]int{}) },
	} {
		func() {
			defer func() {
				if recover() == nil {
					t.Fatalf("unhashable key did not panic")
				}
			}()
			f()
		}()
	}
	// An unhashable VALUE is fine under Store/Load/Delete (never compared) ...
	m.Store("k", []int{1})
	m.Store("k", []int{2})
	m.Delete("k")
	// ... but CompareAndSwap would panic on it (no spec for it).
	m.Store("k", []int{1})
	func() {
		defer func() {
			if recover() == nil {
				t.Fatalf("CompareAndSwap on an uncomparable value did not panic")
			}
		}()
		m.CompareAndSwap("k", []int{1}, 2)
	}()
}

// TestZeroValues: the zero Map is empty wherever it lives (syncMap_own_zero): a local, a package
// variable, new(sync.Map), a zeroed struct's field, an array element, a slice element.
var pkgMap sync.Map

func TestZeroValues(t *testing.T) {
	var local sync.Map
	type wrap struct {
		a  int
		mm sync.Map
	}
	w := new(wrap)
	var arr [3]sync.Map
	sl := make([]sync.Map, 2)
	for i, m := range []*sync.Map{&local, &pkgMap, new(sync.Map), &w.mm, &arr[1], &sl[1], &sync.Map{}} {
		if v, ok := m.Load(""); ok || v != nil {
			t.Fatalf("zero map %d not empty", i)
		}
	}
}

// TestCopyBeforeUseIndependent: a copy of a zero Map made before either is used is an independent
// map (the model: load the zero value at a fraction, allocate it elsewhere, own_zero each).
func TestCopyBeforeUseIndependent(t *testing.T) {
	var a sync.Map
	b := a //nolint:govet // copylocks: deliberate, before first use
	a.Store("k", 1)
	if _, ok := b.Load("k"); ok {
		t.Fatalf("copy before use shares state")
	}
	b.Store("j", 2)
	if _, ok := a.Load("j"); ok {
		t.Fatalf("copy before use shares state (reverse)")
	}
}

// TestCopyAfterUseShares: why syncMap_own_zero must consume the whole points-to. Once used (even
// by a Load alone, which initializes the trie), a copy shares the trie with the original: a Store
// through one is seen through the other. In the model the copy needs a load of the map's memory,
// whose points-to own_zero consumed, so no proof reaches the copy; with the points-to kept (a
// fractional own_zero, say), the copy would get syncMapOwn b ∅ while b holds a's keys.
func TestCopyAfterUseShares(t *testing.T) {
	var a sync.Map
	a.Load("x") // first use: initializes the HashTrieMap
	b := a      //nolint:govet // copylocks
	b.Store("k", 1)
	if v, ok := a.Load("k"); !ok || v != 1 {
		t.Fatalf("expected a copy after use to share the trie; got %v %v", v, ok)
	}
}

// TestZeroStoreEmptiesUsedMap: a store of a zero Map over a used one empties it (and so would a
// struct assignment over a struct holding it). In the model it needs the points-to, consumed.
func TestZeroStoreEmptiesUsedMap(t *testing.T) {
	var a sync.Map
	a.Store("k", 1)
	a = sync.Map{} //nolint:govet
	if _, ok := a.Load("k"); ok {
		t.Fatalf("zero store did not empty the map")
	}
}

// TestRestartEmpty: a restarted process's package-level map is empty again at its package
// variable (the case the hG indexing exists for): the child stores into pkgMap and exits; the next
// child finds it empty. (A second syncMapOwn of the same globalAddr is fine across processes:
// syncMapOwn hG ... is a resource of one process's heap.)
func TestRestartEmpty(t *testing.T) {
	if os.Getenv("SYNCMAP_CHILD") == "1" {
		if _, ok := pkgMap.Load("k"); ok {
			os.Exit(3)
		}
		pkgMap.Store("k", 1)
		os.Exit(0)
	}
	for i := 0; i < 2; i++ {
		cmd := exec.Command(os.Args[0], "-test.run=^TestRestartEmpty$")
		cmd.Env = append(os.Environ(), "SYNCMAP_CHILD=1")
		if err := cmd.Run(); err != nil {
			t.Fatalf("generation %d: %v", i, err)
		}
	}
}

// TestPresentKeyNeverMissed: a consequence of Load's logical atomicity that the trie's pruning
// could break: a key that is present throughout (only ever overwritten) is always found, while
// other keys are inserted and deleted around it (expanding the trie under it and pruning emptied
// indirect nodes, `LoadAndDelete`'s loop), from several goroutines.
func TestPresentKeyNeverMissed(t *testing.T) {
	var m sync.Map
	const fixed = 64
	for i := 0; i < fixed; i++ {
		m.Store("fixed"+strconv.Itoa(i), 0)
	}
	var stop atomic.Bool
	var bad atomic.Int64
	var wg sync.WaitGroup
	for w := 0; w < 4; w++ {
		wg.Add(1)
		go func(w int) { // churn: insert and delete many other keys
			defer wg.Done()
			for i := 0; !stop.Load(); i++ {
				k := "churn" + strconv.Itoa(w) + "-" + strconv.Itoa(i%4096)
				m.Store(k, i)
				m.Delete(k)
			}
		}(w)
	}
	wg.Add(1)
	go func() { // overwrite the fixed keys
		defer wg.Done()
		for i := 0; !stop.Load(); i++ {
			m.Store("fixed"+strconv.Itoa(i%fixed), i)
		}
	}()
	for r := 0; r < 4; r++ {
		wg.Add(1)
		go func(r int) {
			defer wg.Done()
			for i := 0; !stop.Load(); i++ {
				if _, ok := m.Load("fixed" + strconv.Itoa((i+r)%fixed)); !ok {
					bad.Add(1)
				}
			}
		}(r)
	}
	n := 3000000
	if testing.Short() {
		n = 300000
	}
	for i := 0; i < n; i++ {
		if _, ok := m.Load("fixed" + strconv.Itoa(i%fixed)); !ok {
			bad.Add(1)
		}
	}
	stop.Store(true)
	wg.Wait()
	if b := bad.Load(); b != 0 {
		t.Fatalf("%d loads missed a key present throughout", b)
	}
}

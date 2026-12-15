package chord

import (
	"bytes"
	"crypto/sha1"
	"fmt"
	"math/rand"
	"sync"
	"testing"
	"time"
)

// flakyTrans is go-chord's own test transport (MultiLocalTrans, chord_test.go) whose calls
// sometimes fail, as TCPTransport's calls do when they time out: a live vnode then looks dead.
type flakyTrans struct {
	*MultiLocalTrans
	mu   sync.Mutex
	rng  *rand.Rand
	fail float64
}

func (f *flakyTrans) flake() bool {
	f.mu.Lock()
	defer f.mu.Unlock()
	return f.rng.Float64() < f.fail
}

func (f *flakyTrans) Ping(v *Vnode) (bool, error) {
	if f.flake() {
		return false, fmt.Errorf("timeout")
	}
	return f.MultiLocalTrans.Ping(v)
}

func (f *flakyTrans) GetPredecessor(v *Vnode) (*Vnode, error) {
	if f.flake() {
		return nil, fmt.Errorf("timeout")
	}
	return f.MultiLocalTrans.GetPredecessor(v)
}

// dist is the clockwise distance from a to b on the identifier ring.
func dist(a, b []byte) []byte {
	out := make([]byte, len(b))
	borrow := 0
	for i := len(b) - 1; i >= 0; i-- {
		x := int(b[i]) - int(a[i]) - borrow
		borrow = 0
		if x < 0 {
			x += 256
			borrow = 1
		}
		out[i] = byte(x)
	}
	return out
}

// TestLookupSuccessorOrder: with no node leaving or failing, but with some calls failing, a
// lookup for several successors returns a list that repeats a vnode or is not in ring order from
// the key.
func TestLookupSuccessorOrder(t *testing.T) {
	trans := &flakyTrans{MultiLocalTrans: InitMLTransport(), rng: rand.New(rand.NewSource(1)), fail: 0.3}
	conf := func(host string) *Config {
		c := DefaultConfig(host)
		c.StabilizeMin = time.Millisecond
		c.StabilizeMax = 5 * time.Millisecond
		return c
	}
	var rings []*Ring
	r, err := Create(conf("host0"), trans)
	if err != nil {
		t.Fatal(err)
	}
	rings = append(rings, r)
	for i := 1; i < 6; i++ {
		r, err := Join(conf(fmt.Sprintf("host%d", i)), trans, "host0")
		for err != nil {
			time.Sleep(10 * time.Millisecond)
			r, err = Join(conf(fmt.Sprintf("host%d", i)), trans, "host0")
		}
		rings = append(rings, r)
	}
	defer func() {
		for _, r := range rings {
			r.Shutdown()
		}
	}()
	deadline := time.Now().Add(20 * time.Second)
	for k := 0; time.Now().Before(deadline); k++ {
		key := []byte(fmt.Sprintf("k%d", k))
		res, err := rings[k%len(rings)].Lookup(8, key)
		if err != nil {
			continue
		}
		h := sha1.Sum(key)
		seen := map[string]bool{}
		for j, v := range res {
			if seen[v.String()] {
				t.Fatalf("Lookup(8, %q) repeats vnode %s: %v", key, v, res)
			}
			seen[v.String()] = true
			if j > 0 && bytes.Compare(dist(h[:], res[j-1].Id), dist(h[:], v.Id)) >= 0 {
				t.Fatalf("Lookup(8, %q) is not in ring order at %d: %v", key, j, res)
			}
		}
		time.Sleep(time.Millisecond)
	}
}

package chord

import (
	"bytes"
	"crypto/sha1"
	"fmt"
	"sort"
	"testing"
	"time"
)

// TestRestartedNodeRejoinsFix: node B (one vnode) restarts under the same host name, so with the same
// vnode id, and joins the ring again through node A. Once the ring has had time to stabilize, every
// lookup, from either node, must return the key's successor: the first vnode clockwise from the
// key's hash. Every vnode keeps one successor. (issues/go-chord-rejoin-no-successor: fails
// without Join's fallback to the existing host's vnodes.)
func TestRestartedNodeRejoinsFix(t *testing.T) {
	trans := InitMLTransport()
	conf := func(host string) *Config {
		c := fastConf()
		c.Hostname = host
		c.NumSuccessors = 1
		if host == "B" {
			c.NumVnodes = 1
		}
		return c
	}
	rA, err := Create(conf("A"), trans)
	if err != nil {
		t.Fatal(err)
	}
	defer rA.Shutdown()
	rB, err := Join(conf("B"), trans, "A")
	if err != nil {
		t.Fatal(err)
	}
	time.Sleep(500 * time.Millisecond)

	// B restarts: it stops, and joins again through A under the same name.
	rB.Shutdown()
	trans.Deregister("B")
	rB, err = Join(conf("B"), trans, "A")
	if err != nil {
		t.Fatal(err)
	}
	defer rB.Shutdown()
	time.Sleep(2 * time.Second)

	var ids [][]byte
	for _, r := range []*Ring{rA, rB} {
		for _, vn := range r.vnodes {
			ids = append(ids, vn.Id)
		}
	}
	sort.Slice(ids, func(i, j int) bool { return bytes.Compare(ids[i], ids[j]) < 0 })
	wrong := 0
	for k := 0; k < 200; k++ {
		key := []byte(fmt.Sprintf("key%d", k))
		h := sha1.Sum(key)
		want := ids[sort.Search(len(ids), func(i int) bool { return bytes.Compare(ids[i], h[:]) >= 0 })%len(ids)]
		for _, name := range []string{"A", "B"} {
			r := map[string]*Ring{"A": rA, "B": rB}[name]
			res, err := r.Lookup(1, key)
			if err != nil || !bytes.Equal(res[0].Id, want) {
				wrong++
				if wrong <= 2 {
					t.Errorf("node %s: Lookup(1, %q) = %v, %v; want vnode %x", name, key, res, err, want)
				}
			}
		}
	}
	if wrong > 0 {
		vn := rB.vnodes[0]
		t.Errorf("%d of 400 lookups wrong; B's vnode %x has successor %v", wrong, vn.Id, vn.successors[0])
	}
}

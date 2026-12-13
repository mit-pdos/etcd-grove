package chord

import (
	"testing"
	"time"
)

// pingPair is a ring of one node at a and a second TCP transport at b, which calls the ring's
// first vnode.
func pingPair(t *testing.T, a, b string) (*TCPTransport, *TCPTransport, *Ring, *Vnode) {
	ta, err := InitTCPTransport(a, time.Second)
	if err != nil {
		t.Fatal(err)
	}
	conf := DefaultConfig(a)
	conf.StabilizeMin = 10 * time.Millisecond
	conf.StabilizeMax = 50 * time.Millisecond
	r, err := Create(conf, ta)
	if err != nil {
		t.Fatal(err)
	}
	tb, err := InitTCPTransport(b, time.Second)
	if err != nil {
		t.Fatal(err)
	}
	vns, err := tb.ListVnodes(a)
	if err != nil || len(vns) == 0 {
		t.Fatalf("ListVnodes: %v %v", vns, err)
	}
	return ta, tb, r, vns[0]
}

// TestPingAfterGetPredecessor: a Ping of a live vnode, sent on the pooled connection a
// GetPredecessor used before, should report the vnode alive; it reports it dead.
func TestPingAfterGetPredecessor(t *testing.T) {
	ta, tb, r, vn := pingPair(t, "127.0.0.1:10135", "127.0.0.1:10136")
	defer ta.Shutdown()
	defer tb.Shutdown()
	defer r.Shutdown()
	if _, err := tb.GetPredecessor(vn); err != nil {
		t.Fatal(err)
	}
	if ok, err := tb.Ping(vn); !ok || err != nil {
		t.Fatalf("Ping of a live vnode after a GetPredecessor = %v, %v; want true, nil", ok, err)
	}
}

// TestPingAfterSkipSuccessor: a Ping sent on the pooled connection a SkipSuccessor used before
// should succeed; instead the receiving node's process panics.
func TestPingAfterSkipSuccessor(t *testing.T) {
	ta, tb, r, vn := pingPair(t, "127.0.0.1:10137", "127.0.0.1:10138")
	defer ta.Shutdown()
	defer tb.Shutdown()
	defer r.Shutdown()
	other := &Vnode{Id: []byte{1}, Host: "127.0.0.1:10138"}
	if err := tb.SkipSuccessor(vn, other); err != nil {
		t.Fatal(err)
	}
	if ok, err := tb.Ping(vn); !ok || err != nil {
		t.Fatalf("Ping of a live vnode after a SkipSuccessor = %v, %v; want true, nil", ok, err)
	}
}

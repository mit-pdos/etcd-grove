package chord

import (
	"testing"
	"time"
)

// slowVnode is a remote vnode whose FindSuccessors answers only once released.
type slowVnode struct {
	self    *Vnode
	release chan struct{}
}

func (s *slowVnode) GetPredecessor() (*Vnode, error) { return nil, nil }
func (s *slowVnode) Notify(*Vnode) ([]*Vnode, error) { return []*Vnode{s.self}, nil }
func (s *slowVnode) ClearPredecessor(*Vnode) error   { return nil }
func (s *slowVnode) SkipSuccessor(*Vnode) error      { return nil }
func (s *slowVnode) FindSuccessors(n int, key []byte) ([]*Vnode, error) {
	<-s.release
	return []*Vnode{s.self}, nil
}

// TestLookupReachesJoiningNode: node B joins through node A, which is slow to answer. While B's
// Join waits, another node asks B's vnode for a key's successors (as any lookup routed to B
// does). The call should fail or be answered; instead B's process panics.
func TestLookupReachesJoiningNode(t *testing.T) {
	a, b, c := "127.0.0.1:10145", "127.0.0.1:10146", "127.0.0.1:10147"
	ta, err := InitTCPTransport(a, time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer ta.Shutdown()
	slow := &slowVnode{self: &Vnode{Id: []byte{0x80}, Host: a}, release: make(chan struct{})}
	ta.Register(slow.self, slow)
	defer close(slow.release)

	tb, err := InitTCPTransport(b, 5*time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer tb.Shutdown()
	go Join(DefaultConfig(b), tb, a)

	tc, err := InitTCPTransport(c, time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer tc.Shutdown()
	var vns []*Vnode
	for len(vns) == 0 {
		time.Sleep(10 * time.Millisecond)
		vns, _ = tc.ListVnodes(b) // B's vnodes, registered by Join before it has their successors
	}
	if _, err := tc.FindSuccessors(vns[0], 1, []byte{0x01}); err == nil {
		t.Logf("answered")
	}
}

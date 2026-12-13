package chord

import (
	"testing"
	"time"
)

// TestJoinStartingNode: a node joins through a node whose TCP transport is listening but that has
// not created or joined its ring yet. Join should fail with an error ("Remote host has no
// vnodes!"); instead the existing node's process panics.
func TestJoinStartingNode(t *testing.T) {
	ta, err := InitTCPTransport("127.0.0.1:10125", time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer ta.Shutdown()
	tb, err := InitTCPTransport("127.0.0.1:10126", time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer tb.Shutdown()
	// 127.0.0.1:10125 has not called Create or Join yet.
	if _, err := Join(DefaultConfig("127.0.0.1:10126"), tb, "127.0.0.1:10125"); err == nil {
		t.Fatalf("Join through a node with no vnodes succeeded")
	}
}

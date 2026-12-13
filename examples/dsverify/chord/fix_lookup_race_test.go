package chord

import (
	"testing"
	"time"
)

// TestLookupDuringStabilization: two nodes over the TCP transport stabilize (go-chord's own
// periodic maintenance, intervals shortened) while one of them makes lookups and reads their
// results. Run with -race: the vnodes' successor lists, predecessors and finger tables are read
// and written by the stabilization timers, the RPC handlers and Lookup's caller with no
// synchronization, and Lookup returns a slice of a vnode's live successor list.
func TestLookupDuringStabilization(t *testing.T) {
	var rings []*Ring
	for k, addr := range []string{"127.0.0.1:10155", "127.0.0.1:10156"} {
		conf := DefaultConfig(addr)
		conf.StabilizeMin = 5 * time.Millisecond
		conf.StabilizeMax = 15 * time.Millisecond
		trans, err := InitTCPTransport(addr, time.Second)
		if err != nil {
			t.Fatal(err)
		}
		defer trans.Shutdown()
		var r *Ring
		if k == 0 {
			r, err = Create(conf, trans)
		} else {
			r, err = Join(conf, trans, "127.0.0.1:10155")
		}
		if err != nil {
			t.Fatal(err)
		}
		rings = append(rings, r)
	}
	deadline := time.Now().Add(time.Second)
	for i := 0; time.Now().Before(deadline); i++ {
		res, err := rings[1].Lookup(3, []byte{byte(i)})
		if err == nil {
			for _, vn := range res {
				_ = vn.Host
			}
		}
		time.Sleep(time.Millisecond)
	}
	for _, r := range rings {
		r.Shutdown()
	}
}

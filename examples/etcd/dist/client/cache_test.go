package client

import (
	"fmt"
	"math/rand/v2"
	"os"
	"testing"
	"time"

	"github.com/anishathalye/porcupine"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/kvremote"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/txnwork"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// cacheCounts are the counts a checked cache workload reports (cacheNote).
type cacheCounts struct {
	Puts, Gets, Overlapping, Found int
}

// parseCacheNote reads cacheNote's counts back from a Result's note (or a result line's).
func parseCacheNote(note string) (cacheCounts, bool) {
	var c cacheCounts
	_, err := fmt.Sscanf(note, "puts %d, gets %d, overlapping %d, found %d", &c.Puts, &c.Gets, &c.Overlapping, &c.Found)
	return c, err == nil
}

// TestCacheOneMember: the cache workload against an in-process member, its writers' client machines
// on loopback addresses (goroutines here, machines of their own in examples/etcd/dist (its test)):
// the workload is checked (porcupine's check of the Puts and the cache's Gets passes, and the watch,
// progress and final Get checks after it), its gets overlap its Puts, and some find a Put's value.
func TestCacheOneMember(t *testing.T) {
	name := fmt.Sprintf("cachelin%d", os.Getpid()%100000)
	walarea.Reset(t, name)
	base := 23000 + 10*rand.IntN(1000)
	peer, cl := fmt.Sprintf("127.0.0.1:%d", base), fmt.Sprintf("127.0.0.1:%d", base+1)
	s, err := etcdstart.StartServer(name, peer, cl, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	defer s.Stop()
	if err := etcdstart.Serve(s, cl); err != nil {
		t.Fatal(err)
	}
	var nodes []string
	for c := 0; c < 3; c++ {
		a := fmt.Sprintf("127.0.0.1:%d", base+2+c)
		nodes = append(nodes, a)
		go kvremote.Node(c, a, []string{cl})
	}
	time.Sleep(200 * time.Millisecond)
	start := time.Now()
	r := RunCache([]string{cl}, nodes, 40, func() {})
	t.Logf("cache: %v (%v)", r, time.Since(start).Round(time.Millisecond))
	if !r.Checked {
		t.Fatalf("not checked: %v", r)
	}
	c, ok := parseCacheNote(r.Note)
	if !ok {
		t.Fatalf("note %q", r.Note)
	}
	if c.Puts == 0 || c.Gets == 0 || c.Overlapping == 0 || c.Found == 0 {
		t.Fatalf("vacuous: %+v", c)
	}
}

// putOp and getOp are a writer's Put and a reader's get of the cache workload's history.
func putOp(id int, call, ret int64, key, val string, rev int64) porcupine.Operation {
	return porcupine.Operation{ClientId: id, Call: call, Return: ret,
		Input: txnwork.Input{Kind: txnwork.KPut, Key: key, Val: val}, Output: txnwork.Output{Rev: rev}}
}

func getOp(id int, call, ret int64, key string, out txnwork.Output) porcupine.Operation {
	return porcupine.Operation{ClientId: id, Call: call, Return: ret,
		Input: txnwork.Input{Kind: txnwork.KRange, Key: key}, Output: out}
}

// panics reports whether f panics.
func panics(f func()) (p bool) {
	defer func() {
		if recover() != nil {
			p = true
		}
	}()
	f()
	return false
}

// TestCheckCacheLin: checkCacheLin accepts linearizable histories of the cache workload (a get
// overlapping a Put may read either side; an unanswered Put may take effect later) and panics on a
// get that reads an older value than a Put that returned before the get was called.
func TestCheckCacheLin(t *testing.T) {
	k := txnwork.Keys()[0]
	vA := txnwork.Output{Rev: 2, Count: 1, KVs: []txnwork.KV{{Key: k, R: txnwork.VR{Val: "a", Mod: 2, Ver: 1, Create: 2}}}}
	vB := txnwork.Output{Rev: 3, Count: 1, KVs: []txnwork.KV{{Key: k, R: txnwork.VR{Val: "b", Mod: 3, Ver: 2, Create: 2}}}}
	ok := [][]porcupine.Operation{
		{putOp(0, 1, 2, k, "a", 2), getOp(3, 3, 4, k, vA)},
		// a get overlapping the Put of b reads a or b
		{putOp(0, 1, 2, k, "a", 2), putOp(1, 3, 6, k, "b", 3), getOp(3, 4, 5, k, vA)},
		{putOp(0, 1, 2, k, "a", 2), putOp(1, 3, 6, k, "b", 3), getOp(3, 4, 5, k, vB)},
		// an unanswered Put of b takes effect after the get of a
		{putOp(0, 1, 2, k, "a", 2), {ClientId: 1, Call: 3, Return: 4,
			Input: txnwork.Input{Kind: txnwork.KPut, Key: k, Val: "b"}, Output: txnwork.Output{Err: true}},
			getOp(3, 5, 6, k, vA), getOp(4, 7, 8, k, vB)},
		// a failed get constrains nothing
		{putOp(0, 1, 2, k, "a", 2), getOp(3, 3, 4, k, txnwork.Output{Err: true})},
	}
	for i, h := range ok {
		if panics(func() { checkCacheLin(h) }) {
			t.Errorf("history %d: rejected", i)
		}
	}
	bad := [][]porcupine.Operation{
		// the get, called after the Put of a returned, reads the empty store
		{putOp(0, 1, 2, k, "a", 2), getOp(3, 3, 4, k, txnwork.Output{Rev: 1})},
		// the get, called after the Put of b returned, reads a
		{putOp(0, 1, 2, k, "a", 2), putOp(1, 3, 4, k, "b", 3), getOp(3, 5, 6, k, vA)},
		// two gets in order read b then a
		{putOp(0, 1, 2, k, "a", 2), putOp(1, 3, 10, k, "b", 3), getOp(3, 4, 5, k, vB), getOp(4, 6, 7, k, vA)},
	}
	for i, h := range bad {
		if !panics(func() { checkCacheLin(h) }) {
			t.Errorf("history %d: accepted", i)
		}
	}
}

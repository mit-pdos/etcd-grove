package client

import (
	"fmt"
	"math/rand/v2"
	"os"
	"testing"

	"go.etcd.io/etcd/client/v3/naming/endpoints"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// TestNamingThreeMembers: the naming workload against three in-process members: it is checked, with every
// update made (no fault here) and reported, and with every List and some state of the resolver compared.
func TestNamingThreeMembers(t *testing.T) {
	pfx := fmt.Sprintf("naming%d", os.Getpid()%100000)
	base := uint64(24000 + 10*rand.IntN(1000))
	ms := etcdstart.Members(pfx, 3, base, base+3)
	walarea.ResetMembers(t, ms)
	t.Cleanup(func() {
		for _, m := range ms {
			os.RemoveAll(walarea.Area(m.Name))
			os.RemoveAll(walarea.DataDir(m.Name))
		}
	})
	srvs, err := etcdstart.StartMembers(ms, pfx, etcdstart.NoSnapCount, etcdstart.NoSnapCatchUp, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	var eps []string
	for i, m := range ms {
		defer srvs[i].Stop()
		if err := etcdstart.Serve(srvs[i], m.Client); err != nil {
			t.Fatal(err)
		}
		eps = append(eps, m.Client)
	}
	if !AwaitCluster(eps) {
		t.Fatal("the cluster never served a read")
	}
	r := RunNaming(eps, func() {})
	t.Logf("naming: %v", r)
	var ups, ops, lists, states int
	if _, err := fmt.Sscanf(r.Note, "updates %d of %d, lists %d, resolver states %d", &ups, &ops, &lists, &states); err != nil || !r.Checked {
		t.Fatalf("not checked: %v (%v)", r, err)
	}
	if ups != 51 || ops != 51 || lists != 50 || states == 0 {
		t.Fatalf("an update or a List failed, or no resolver state was compared: %v", r)
	}
	// the check is live on a real cluster: an endpoint someone else registers during the workload
	cli, err := newClient(eps)
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	em, err := endpoints.NewManager(cli, namingTarget)
	if err != nil {
		t.Fatal(err)
	}
	if !panics(func() {
		RunNaming(eps, func() {
			if err := em.AddEndpoint(t.Context(), namingTarget+"/rogue", endpoints.Endpoint{Addr: "rogue"}); err != nil {
				t.Fatal(err)
			}
		})
	}) {
		t.Fatal("RunNaming did not panic on an endpoint it never registered")
	}
}

// TestNamingChecks: the checks accept the histories etcd allows and panic on the wrong ones.
func TestNamingChecks(t *testing.T) {
	add, del := namingAdd, namingDel
	req := func(ok bool, ups ...*endpoints.UpdateWithOpts) namingOp { return namingOp{ups, ok} }
	seq := func(ups ...*endpoints.UpdateWithOpts) []*endpoints.Update {
		var got []*endpoints.Update
		for _, u := range ups {
			got = append(got, &endpoints.Update{Op: u.Op, Key: u.Key, Endpoint: u.Endpoint})
		}
		return got
	}
	// a0 registered, replaced by b0, b0's removal unknown, a1 registered, last registered
	ops := []namingOp{req(true, add("a0")), req(true, del("a0"), add("b0")), req(false, del("b0")),
		req(true, add("a1")), req(true, add("last"))}
	h := namingHistory(seq(add("a0"), del("a0"), add("b0"), add("a1"), del("b0"), add("last")), ops) // late
	if len(h) != 6 || namingFind(h, 0, []string{"a1", "b0"}) != 3 || namingFind(h, 4, []string{"b0"}) != -1 {
		t.Fatalf("history %v", h)
	}
	if namingFind(h, 0, []string{"a0", "b0"}) != -1 {
		t.Fatal("a replacement seen half done passed")
	}
	namingHistory(seq(add("a0"), del("a0"), add("b0"), add("a1"), add("last")), ops) // never applied
	wrongAddr := seq(add("a0"))
	wrongAddr[0].Endpoint.Addr = "x"
	meta := seq(add("a0"))
	meta[0].Endpoint.Metadata = "x"
	for name, got := range map[string][]*endpoints.Update{
		"missed":       seq(add("a0"), del("a0"), add("b0"), add("last")),
		"reordered":    seq(add("a0"), add("a1"), del("a0"), add("b0"), add("last")),
		"early":        seq(add("a0"), del("b0"), del("a0"), add("b0")),
		"twice":        seq(add("a0"), add("a0")),
		"split":        seq(add("a0"), del("a0"), add("a1"), add("b0")),
		"half":         seq(add("a0"), del("a0")),
		"never sent":   seq(add("c")),
		"wrong addr":   wrongAddr,
		"has metadata": meta,
	} {
		if !panics(func() { namingHistory(got, ops) }) {
			t.Errorf("%s: no panic", name)
		}
	}
}

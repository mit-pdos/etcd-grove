package client

import (
	"context"
	"fmt"
	"math/rand/v2"
	"os"
	"testing"

	"go.etcd.io/etcd/api/v3/mvccpb"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// TestKubeThreeMembers: the kube workload against three in-process members: checked, with every check
// reached and some requests refused. Run again, it panics: the first run's counters are still there, as if
// increments were made twice.
func TestKubeThreeMembers(t *testing.T) {
	pfx := fmt.Sprintf("kube%d", os.Getpid()%100000)
	base := uint64(24000 + 10*rand.IntN(700))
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
	r := RunKube(eps)
	t.Logf("kube: %v", r)
	var ups, refused, lists, pages, counts int
	if _, err := fmt.Sscanf(r.Note, "increments %d, refused %d, lists %d, pages %d, counts %d", &ups, &refused, &lists, &pages, &counts); err != nil || !r.Checked {
		t.Fatalf("not checked: %v (%v)", r, err)
	}
	if ups == 0 || refused == 0 || lists != kubeRounds || pages < kubeRounds || counts != kubeRounds {
		t.Fatalf("a check was not reached: %v", r)
	}
	cli, err := newClient(eps)
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	// a counter that is surely there, for a second run that deletes some
	if _, err := cli.Put(context.Background(), kubePrefix+"extra", "1000000"); err != nil {
		t.Fatal(err)
	}
	if !panics(func() { RunKube(eps) }) {
		t.Fatal("RunKube did not panic on increments it never made")
	}
}

// TestKubeChecks: a refusal is wrong exactly if the counter had not changed.
func TestKubeChecks(t *testing.T) {
	for _, c := range []struct {
		kv  *mvccpb.KeyValue
		rev int64
		bad bool
	}{{nil, 0, true}, {nil, 5, false}, {&mvccpb.KeyValue{ModRevision: 5}, 5, true},
		{&mvccpb.KeyValue{ModRevision: 4}, 5, true}, {&mvccpb.KeyValue{ModRevision: 6}, 5, false},
		{&mvccpb.KeyValue{ModRevision: 6}, 0, false}} {
		if panics(func() { kubeRefused(c.kv, c.rev) }) != c.bad {
			t.Errorf("refused at %d, found %v: panicked %v", c.rev, c.kv, !c.bad)
		}
	}
}

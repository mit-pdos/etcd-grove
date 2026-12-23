package client

import (
	"context"
	"fmt"
	"maps"
	"math/rand/v2"
	"os"
	"strings"
	"testing"
	"time"

	"go.uber.org/zap"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/mirror"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// TestMirrorThreeMembers: the mirror workload against three in-process members compares every round's
// copy when nothing compacts, also over a prefix of more keys than one of SyncBase's pages (1000), and
// runs beside the compact workload, where a compaction may skip rounds; and its check is live: it
// panics on a base missing a key, on a dropped or an altered update, and on a copy of another revision.
func TestMirrorThreeMembers(t *testing.T) {
	pfx := fmt.Sprintf("mirror%d", os.Getpid()%100000)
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
	all := fmt.Sprintf("rounds compared: %d", mirrorRounds)
	if r := RunMirror(eps); !r.Checked || r.Note != all {
		t.Fatalf("a round was not compared: %v", r)
	}

	// beside compactions
	done := make(chan Result)
	go func() { done <- RunCompact(eps) }()
	r := RunMirror(eps)
	t.Logf("beside compact: mirror %v, compact %v", r, <-done)

	// a base of three pages
	cli, err := newClient(eps)
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	for i := 0; i < 2500; i += 100 {
		var ops []clientv3.Op
		for j := i; j < i+100; j++ {
			ops = append(ops, clientv3.OpPut(fmt.Sprintf("%sbig%04d", mirrorPrefix, j), "x"))
		}
		if _, err := cli.Txn(ctx).Then(ops...).Commit(); err != nil {
			t.Fatal(err)
		}
	}
	if r := RunMirror(eps); !r.Checked || r.Note != all {
		t.Fatalf("a round of the large prefix was not compared: %v", r)
	}

	// the check is live
	s := mirror.NewSyncer(cli, mirrorPrefix, 0)
	copied := map[string]mirrorKV{}
	rch, ech := s.SyncBase(ctx)
	pages := 0
	for resp := range rch {
		pages++
		for _, kv := range resp.Kvs {
			copied[string(kv.Key)] = mirrorOf(kv)
		}
	}
	if err := <-ech; err != nil || pages != 3 {
		t.Fatalf("SyncBase: %d pages, %v", pages, err)
	}
	k := mirrorPrefix + "k0"
	p1, err := cli.Put(ctx, k, "one")
	if err != nil {
		t.Fatal(err)
	}
	p2, err := cli.Put(ctx, mirrorPrefix+"k1", "two")
	if err != nil {
		t.Fatal(err)
	}
	r1, r2 := p1.Header.Revision, p2.Header.Revision
	// updates runs mirrorUpdates over a copy of the base changed by f and the updates changed by g
	updates := func(f func(map[string]mirrorKV), g func(*clientv3.WatchResponse)) func() {
		return func() {
			wctx, wcancel := context.WithCancel(ctx)
			defer wcancel()
			m := maps.Clone(copied)
			f(m)
			out := make(chan clientv3.WatchResponse, 16)
			got := 0
			for wresp := range s.SyncUpdates(wctx) {
				got += len(wresp.Events)
				g(&wresp)
				out <- wresp
				if got == 2 {
					break
				}
			}
			close(out)
			if end := mirrorUpdates(cli, m, out, r2); end != r2 {
				t.Errorf("mirrorUpdates: compared at %d, not %d", end, r2)
			}
		}
	}
	noBase := func(map[string]mirrorKV) {}
	noUpd := func(*clientv3.WatchResponse) {}
	updates(noBase, noUpd)() // a right copy passes
	for name, f := range map[string]func(){
		"a base missing a key":     updates(func(m map[string]mirrorKV) { delete(m, mirrorPrefix+"big1000") }, noUpd),
		"a base with an extra key": updates(func(m map[string]mirrorKV) { m[mirrorPrefix+"zz"] = mirrorKV{} }, noUpd),
		"a base missing a key the updates write": updates(func(m map[string]mirrorKV) {
			if _, ok := m[k]; ok {
				delete(m, k)
			} else {
				m[k] = mirrorKV{}
			}
		}, noUpd),
		"a dropped update": updates(noBase, func(w *clientv3.WatchResponse) {
			if len(w.Events) > 0 && w.Events[0].Kv.ModRevision == r1 {
				w.Events = w.Events[1:]
			}
		}),
		"an altered update": updates(noBase, func(w *clientv3.WatchResponse) {
			for _, e := range w.Events {
				e.Kv.Version++
			}
		}),
		"a copy of an earlier revision": func() { mirrorCheck(cli, copied, r2) },
	} {
		if !panicsMirror(f) {
			t.Errorf("no panic on %s", name)
		}
	}
}

// panicsMirror says whether f panics with one of the mirror checker's messages.
func panicsMirror(f func()) (b bool) {
	defer func() {
		if e := recover(); e != nil {
			m, ok := e.(string)
			b = ok && strings.HasPrefix(m, "dist mirror: ")
		}
	}()
	f()
	return false
}

package recipecheck

import (
	"context"
	"net"
	"testing"
	"time"

	"go.etcd.io/etcd/client/pkg/v3/types"
	clientv3 "go.etcd.io/etcd/client/v3"
	recipe "go.etcd.io/etcd/client/v3/experimental/recipes"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc"
	"go.etcd.io/etcd/server/v3/features"
	"go.uber.org/zap"
)

func TestCheck(t *testing.T) {
	check := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	l, err := net.Listen("tcp", "127.0.0.1:0")
	check(err)
	defer l.Close()
	addr := l.Addr().String()
	peer := types.URLs{{Scheme: "http", Host: "127.0.0.1:2380"}}
	s, err := etcdserver.NewServer(config.ServerConfig{
		Name:                "recipecheck",
		DataDir:             t.TempDir(),
		InitialPeerURLsMap:  types.URLsMap{"recipecheck": peer},
		PeerURLs:            peer,
		ClientURLs:          types.URLs{{Scheme: "http", Host: addr}},
		InitialClusterToken: "recipecheck",
		NewCluster:          true,
		TickMs:              100,
		ElectionTicks:       10,
		SnapshotCount:       etcdserver.DefaultSnapshotCount,
		MaxTxnOps:           128,
		MaxRequestBytes:     1536 * 1024,
		Logger:              zap.NewNop(),
		ServerFeatureGate:   features.NewDefaultServerFeatureGate("recipecheck", zap.NewNop()),
	})
	check(err)
	s.Start()
	defer s.Stop()
	gs := v3rpc.Server(s, nil, nil)
	go gs.Serve(l)
	defer gs.Stop()
	ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
	defer cancel()
	select {
	case <-s.ReadyNotify():
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}
	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{addr}, Logger: zap.NewNop()})
	check(err)
	defer cli.Close()
	if !Check(ctx, cli) {
		t.Fatal("queue and barrier trial incomplete")
	}
	const prefix = "recipes/q"
	const key = "recipes/barrier"
	left, err := cli.Get(ctx, prefix+"/", clientv3.WithPrefix())
	check(err)
	if len(left.Kvs) != 1 || string(left.Kvs[0].Value) != "second" {
		t.Fatal("expected only the second item under the real queue prefix")
	}
	absent, err := cli.Get(ctx, key)
	check(err)
	if len(absent.Kvs) != 0 {
		t.Fatal("barrier still held")
	}

	// Force the lexical key order to disagree with enqueue order.
	_, err = cli.Delete(ctx, prefix, clientv3.WithPrefix())
	check(err)
	_, err = cli.Put(ctx, prefix+"/z", "older")
	check(err)
	_, err = cli.Put(ctx, prefix+"/a", "newer")
	check(err)
	before, err := cli.Get(ctx, prefix, clientv3.WithPrefix())
	check(err)
	got, err := recipe.NewQueue(cli, prefix).Dequeue()
	check(err)
	after, err := cli.Get(ctx, prefix, clientv3.WithPrefix())
	check(err)
	if len(before.Kvs) != 2 || len(after.Kvs) != 1 || got != "older" {
		t.Fatal("missing reversed queue fixture")
	}
	x, y, w := before.Kvs[0], before.Kvs[1], after.Kvs[0]
	if !checkFIFO(got, x, y, w) || !checkFIFO(got, y, x, w) {
		t.Fatal("one of the two survivor cases failed")
	}
	mustPanic(t, "dist recipes: wrong queue claim", func() { checkFIFO("wrong", x, y, w) })
	mustPanic(t, "dist recipes: wrong queue claim", func() { checkFIFO("newer", x, y, y) })

	// A single transaction can create two distinct items at the same revision.
	_, err = cli.Txn(ctx).Then(clientv3.OpPut(prefix+"/a", "a"), clientv3.OpPut(prefix+"/z", "z")).Commit()
	check(err)
	tied, err := cli.Get(ctx, prefix, clientv3.WithPrefix())
	check(err)
	if len(tied.Kvs) != 2 || tied.Kvs[0].ModRevision != tied.Kvs[1].ModRevision {
		t.Fatal("missing tied queue fixture")
	}
	x, y = tied.Kvs[0], tied.Kvs[1]
	if !checkFIFO("a", x, y, y) || !checkFIFO("z", x, y, x) {
		t.Fatal("equal revisions must allow either item")
	}

	// A rewrite of the survivor makes the trial inconclusive.
	_, err = cli.Delete(ctx, prefix, clientv3.WithPrefix())
	check(err)
	rewrite := &rewriteSurvivor{KV: cli.KV, caller: ctx}
	if checkQueue(ctx, &clientv3.Client{KV: rewrite, Watcher: cli.Watcher}) || !rewrite.changed {
		t.Fatal("a rewritten survivor counted as FIFO evidence")
	}

	// Wait on a different, absent key to simulate a premature return.
	b := recipe.NewBarrier(cli, key)
	check(b.Hold())
	held, err := cli.Get(ctx, key)
	check(err)
	rev := held.Header.Revision
	other := recipe.NewBarrier(cli, "recipes/absent")
	mustPanic(t, "dist recipes: barrier generation survived Wait", func() { checkWait(ctx, cli, other, rev) })

	closed := recipe.NewBarrier(&clientv3.Client{KV: cli.KV, Watcher: closedWatch{cli.Watcher}}, key)
	if checkWait(ctx, cli, closed, rev) {
		t.Fatal("watch closed before release counted as success")
	}

	// Force Wait down the real watch path before releasing the barrier.
	watcher := observedWatch{cli.Watcher, make(chan string, 1)}
	watched := recipe.NewBarrier(&clientv3.Client{KV: cli.KV, Watcher: watcher}, key)
	done := make(chan bool, 1)
	go func() { done <- checkWait(ctx, cli, watched, rev) }()
	select {
	case k := <-watcher.opened:
		if k != key {
			t.Fatalf("watching %q", k)
		}
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}
	check(b.Release())
	select {
	case ok := <-done:
		if !ok {
			t.Fatal("barrier watch incomplete")
		}
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}
	check(b.Hold())
	if !checkWait(ctx, cli, other, rev) {
		t.Fatal("recreated barrier rejected")
	}
	stopped, stop := context.WithCancel(ctx)
	stop()
	if checkWait(stopped, cli, other, rev) {
		t.Fatal("failed point read treated as proof of release")
	}
}

// Only rewrite between the real Dequeue and the checker's second prefix read.
// The recipe uses its own context for queue operations.
type rewriteSurvivor struct {
	clientv3.KV
	caller        context.Context
	seen, changed bool
}

func (s *rewriteSurvivor) Get(ctx context.Context, key string, opts ...clientv3.OpOption) (*clientv3.GetResponse, error) {
	if ctx == s.caller && key == "recipes/q" {
		if s.seen {
			r, err := s.KV.Get(ctx, key, opts...)
			if err != nil || len(r.Kvs) != 1 {
				return r, err
			}
			if _, err := s.KV.Put(ctx, string(r.Kvs[0].Key), "rewritten"); err != nil {
				return nil, err
			}
			s.changed = true
		}
		s.seen = true
	}
	return s.KV.Get(ctx, key, opts...)
}

type closedWatch struct{ clientv3.Watcher }

func (closedWatch) Watch(context.Context, string, ...clientv3.OpOption) clientv3.WatchChan {
	ch := make(chan clientv3.WatchResponse)
	close(ch)
	return ch
}

type observedWatch struct {
	clientv3.Watcher
	opened chan string
}

func (w observedWatch) Watch(ctx context.Context, key string, opts ...clientv3.OpOption) clientv3.WatchChan {
	ch := w.Watcher.Watch(ctx, key, opts...)
	w.opened <- key
	return ch
}

func mustPanic(t *testing.T, want string, f func()) {
	t.Helper()
	defer func() {
		if got := recover(); got != want {
			t.Fatalf("panic %v, wanted %q", got, want)
		}
	}()
	f()
}

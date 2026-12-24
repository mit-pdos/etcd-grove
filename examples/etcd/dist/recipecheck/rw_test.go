package recipecheck

import (
	"context"
	"net/url"
	"strings"
	"testing"
	"time"

	"go.etcd.io/etcd/api/v3/mvccpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/concurrency"
	recipe "go.etcd.io/etcd/client/v3/experimental/recipes"
	"go.etcd.io/etcd/server/v3/embed"
	"go.uber.org/zap"
)

func TestCheckRW(t *testing.T) {
	check := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
	defer cancel()
	cfg := embed.NewConfig()
	cfg.Dir = t.TempDir()
	cfg.LogLevel = "fatal"
	cfg.ListenClientUrls = []url.URL{{Scheme: "http", Host: "127.0.0.1:0"}}
	cfg.ListenPeerUrls = []url.URL{{Scheme: "http", Host: "127.0.0.1:0"}}
	srv, err := embed.StartEtcd(cfg)
	check(err)
	defer srv.Close()
	select {
	case <-srv.Server.ReadyNotify():
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}
	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{srv.Clients[0].Addr().String()}, Logger: zap.NewNop()})
	check(err)
	defer cli.Close()
	session := func() *concurrency.Session {
		s, err := concurrency.NewSession(cli, concurrency.WithContext(ctx), concurrency.WithTTL(5))
		check(err)
		return s
	}
	a, b := session(), session()
	defer a.Close()
	defer b.Close()
	if a.Lease() == b.Lease() || !CheckRW(ctx, cli, a, b) {
		t.Fatal("reader and writer trial incomplete")
	}

	// Ensure the reader and writer both unlock on observation errors.
	stopped, stop := context.WithCancel(ctx)
	stop()
	if CheckRW(stopped, cli, a, b) || checkWriter(stopped, cli, b, 0) {
		t.Fatal("canceled read counted as a check")
	}
	left, err := cli.Get(ctx, "recipes/rw/", clientv3.WithPrefix())
	check(err)
	if len(left.Kvs) != 0 {
		t.Fatal("lock leaked after failed observation")
	}

	// Force the real writer to wait on the reader, then release it.
	const prefix = "recipes/rw/read/"
	m := recipe.NewRWMutex(a, "recipes/rw")
	check(m.RLock())
	before, err := cli.Get(ctx, prefix, clientv3.WithPrefix())
	check(err)
	if len(before.Kvs) != 1 || before.Kvs[0].Lease != int64(a.Lease()) {
		t.Fatal("reader missing from reader prefix")
	}
	rev := before.Header.Revision
	watch := observedWatch{cli.Watcher, make(chan string, 1)}
	cli.Watcher = watch
	done := make(chan bool, 1)
	go func() { done <- checkWriter(ctx, cli, b, rev) }()
	select {
	case k := <-watch.opened:
		if !strings.HasPrefix(k, prefix) || k != string(before.Kvs[0].Key) {
			t.Fatalf("writer watched %q", k)
		}
	case ok := <-done:
		t.Fatalf("writer returned %v without watching", ok)
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}
	check(m.RUnlock())
	select {
	case ok := <-done:
		if !ok {
			t.Fatal("writer check incomplete")
		}
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}

	// Accept a later reader. A stale item anywhere must fail the scan.
	check(m.RLock())
	later, err := cli.Get(ctx, prefix, clientv3.WithPrefix())
	check(err)
	check(m.RUnlock())
	if len(later.Kvs) != 1 || !allNewer(later.Kvs, rev) ||
		allNewer([]*mvccpb.KeyValue{later.Kvs[0], before.Kvs[0]}, rev) {
		t.Fatal("incorrect reader revision check")
	}

	// Substitute the old reader snapshot for the final observation only.
	// The session's real client still executes Lock against the live store.
	stale := &clientv3.Client{KV: staleReader{cli.KV, before}}
	mustPanic(t, "dist recipes: earlier reader survived writer Lock", func() {
		checkWriter(ctx, stale, b, rev)
	})
}

type staleReader struct {
	clientv3.KV
	old *clientv3.GetResponse
}

func (s staleReader) Get(context.Context, string, ...clientv3.OpOption) (*clientv3.GetResponse, error) {
	return s.old, nil
}

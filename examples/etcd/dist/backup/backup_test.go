package backup

import (
	"net"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"go.etcd.io/etcd/client/pkg/v3/types"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc"
	"go.etcd.io/etcd/server/v3/features"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

func check(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

// Each cluster has one voter. It needs no peer listener. The client listener
// gets a fresh port, and the restored member gets a new name, token and WAL.
func start(t *testing.T, dir, name, peerURL string, fresh bool) *clientv3.Client {
	t.Helper()
	lg := zap.NewNop()
	peer, err := types.NewURLs([]string{peerURL})
	check(t, err)
	l, err := net.Listen("tcp", "127.0.0.1:0")
	check(t, err)
	t.Cleanup(func() { l.Close() })
	addr := l.Addr().String()
	s, err := etcdserver.NewServer(config.ServerConfig{
		Name: name, DataDir: dir, InitialClusterToken: name, NewCluster: fresh,
		InitialPeerURLsMap: types.URLsMap{name: peer}, PeerURLs: peer,
		ClientURLs: types.URLs{{Scheme: "http", Host: addr}},
		TickMs:     50, ElectionTicks: 10, SnapshotCount: etcdstart.NoSnapCount,
		SnapshotCatchUpEntries: etcdstart.NoSnapCatchUp,
		MaxTxnOps:              128, MaxRequestBytes: 1536 * 1024,
		AuthToken: "simple", TokenTTL: 300, Logger: lg,
		ServerFeatureGate: features.NewDefaultServerFeatureGate(name, lg),
	})
	check(t, err)
	s.Start()
	t.Cleanup(s.Stop)
	select {
	case <-s.ReadyNotify():
	case <-time.After(10 * time.Second):
		t.Fatal("member did not become ready")
	}
	gs := v3rpc.Server(s, nil, nil)
	go gs.Serve(l)
	t.Cleanup(gs.Stop)
	cli, err := etcdstart.NewClient(addr, lg)
	check(t, err)
	t.Cleanup(func() { cli.Close() })
	return cli
}

func TestRoundTrip(t *testing.T) {
	dir := t.TempDir()
	c := start(t, filepath.Join(dir, "source"), "source", "http://127.0.0.1:2380", true)
	ctx := t.Context()
	_, err := c.Put(ctx, "a", "old")
	check(t, err)
	_, err = c.Put(ctx, "b", "gone")
	check(t, err)
	_, err = c.Put(ctx, "a", strings.Repeat("\x00\xff", 32768))
	check(t, err)
	_, err = c.Delete(ctx, "b")
	check(t, err)
	_, err = c.Put(ctx, "c", "")
	check(t, err)
	work := t.TempDir()
	check(t, os.Mkdir(filepath.Join(work, "out"), 0700))
	if !Run(c.Endpoints()[0], work) {
		t.Fatal("no comparison")
	}
	if before, ok := history(work + "/before"); !ok || len(before.rows) != 5 {
		t.Fatalf("got %d records, expected 5", len(before.rows))
	}
}

func TestMismatch(t *testing.T) {
	want := []record{{"rev1", "value"}, {"rev2", ""}}
	for _, got := range []bucket{
		{},
		{true, want[:1]},
		{true, []record{want[1], want[0]}},
		{true, []record{want[0], {"rev2", "other"}}},
	} {
		func() {
			defer func() {
				if recover() == nil {
					t.Fatal("mismatch passed")
				}
			}()
			checkHistory(bucket{true, want}, got)
		}()
	}
}

// Break the private-directory precondition to force failures after Save.
// A skipped comparison here would let a broken backup pass unnoticed.
func TestFailureAfterSave(t *testing.T) {
	c := start(t, filepath.Join(t.TempDir(), "source"), "source", "http://127.0.0.1:2380", true)
	for _, name := range []string{"before", "out/existing"} {
		t.Run(name, func(t *testing.T) {
			work := t.TempDir()
			check(t, os.Mkdir(filepath.Join(work, "out"), 0700))
			check(t, os.Mkdir(filepath.Join(work, name), 0700))
			defer func() {
				if recover() == nil {
					t.Fatal("expected a panic after Save")
				}
				_, err := os.Stat(filepath.Join(work, "db"))
				check(t, err)
			}()
			Run(c.Endpoints()[0], work)
		})
	}
}

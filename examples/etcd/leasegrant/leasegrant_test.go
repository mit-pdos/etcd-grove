package leasegrant

import (
	"context"
	"testing"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// TestSingleMemberLeaseGrant checks a live lease immediately after Grant.
// The long TTL is a test condition. A real lease can expire between RPCs.
func TestSingleMemberLeaseGrant(t *testing.T) {
	const (
		clientAddr = "127.0.0.1:23956"
		peerAddr   = "127.0.0.1:23966"
		grantTTL   = 600
	)
	t.Chdir(t.TempDir())
	walarea.Reset(t, "leasegrant")
	lg := zap.NewNop()
	s, err := etcdstart.StartServer("leasegrant", peerAddr, clientAddr, lg)
	if err != nil {
		t.Fatal(err)
	}
	defer s.Stop()
	if err := etcdstart.Serve(s, clientAddr); err != nil {
		t.Fatal(err)
	}
	cli, err := etcdstart.NewClient(clientAddr, lg)
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	ctx, cancel := context.WithTimeout(t.Context(), etcdstart.RequestTimeout)
	g, err := cli.Lease.Grant(ctx, grantTTL)
	cancel()
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel = context.WithTimeout(t.Context(), etcdstart.RequestTimeout)
	ls, err := cli.Lease.Leases(ctx)
	cancel()
	if err != nil {
		t.Fatal(err)
	}
	if len(ls.Leases) != 1 || ls.Leases[0].ID != g.ID {
		t.Fatalf("expected only granted lease %v, got %v", g.ID, ls.Leases)
	}

	// Check the same lease from a new client, including its remaining TTL.
	reader, err := clientv3.New(clientv3.Config{Endpoints: []string{clientAddr}, Logger: lg})
	if err != nil {
		t.Fatal(err)
	}
	defer reader.Close()
	ctx, cancel = context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()
	ls, err = reader.Leases(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if len(ls.Leases) != 1 || ls.Leases[0].ID != g.ID {
		t.Fatalf("expected new client to list only lease %v, got %v", g.ID, ls.Leases)
	}
	ttl, err := reader.TimeToLive(ctx, g.ID)
	if err != nil || ttl.TTL <= 0 || ttl.GrantedTTL != grantTTL {
		t.Fatalf("TimeToLive of the granted lease: %v %v", ttl, err)
	}
}

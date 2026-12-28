package server

import (
	"context"
	"errors"
	"net"
	"net/http"

	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// Join starts a learner on a fresh disk after MemberAddAsLearner. Both
// addresses serve the same member so the peer URL can change while it runs.
// The membership process owns the server and its listeners until it exits.
func Join(ctx context.Context, d deployment.Deployment, peer, next, client, dir string) error {
	if proxyEnvSet() {
		return errors.New("proxy environment set")
	}
	c := ConfigOf(d, 0)
	c.Name, c.Peer, c.Client = "joining", peer, client
	c.Cluster = append(c.Cluster, Peer{Name: c.Name, Addr: peer})
	lg := zap.NewNop()
	cfg := serverConfig(c, lg)
	cfg.DataDir, cfg.DedicatedWALDir = dir, ""
	cfg.NewCluster = false
	cfg.StrictReconfigCheck = true
	cfg.MaxLearners = 1
	first, err := net.Listen("tcp", peer)
	if err != nil {
		return err
	}
	second, err := net.Listen("tcp", next)
	if err != nil {
		first.Close()
		return err
	}
	s, err := etcdserver.NewServer(cfg)
	if err != nil {
		first.Close()
		second.Close()
		return err
	}
	s.Start()
	h := etcdhttp.NewPeerHandler(lg, s)
	go http.Serve(first, h)
	go http.Serve(second, h)
	select {
	case <-ctx.Done():
		return ctx.Err()
	case <-s.ReadyNotify():
		return etcdstart.Serve(s, client)
	}
}

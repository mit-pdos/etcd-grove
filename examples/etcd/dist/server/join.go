package server

import (
	"context"
	"errors"
	"net"
	"net/http"
	"os"
	"time"

	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc"
	"go.uber.org/zap"
	"google.golang.org/grpc"
	"google.golang.org/grpc/keepalive"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
)

// Join starts a learner on a fresh disk after MemberAddAsLearner. Both
// addresses serve the same member so the peer URL can change while it runs.
// Stop the member and release all three addresses before another join.
func Join(ctx context.Context, d deployment.Deployment, peer, next, client, dir string) (func(), error) {
	if proxyEnvSet() {
		return nil, errors.New("proxy environment set")
	}
	c := ConfigOf(d, 0)
	c.Name, c.Peer, c.Client = "joining", peer, client
	c.Cluster = append(c.Cluster, Peer{Name: c.Name, Addr: peer})
	lg := zap.NewNop()
	cfg := serverConfig(c, lg)
	// AddrOk restricts the suffix to a single IPv4:port component.
	if !deployment.AddrOk(client) {
		return nil, errors.New("invalid joining client address")
	}
	data := dir + "/etcd-grove-member-" + client
	if err := os.Mkdir(data, 0700); err != nil {
		return nil, err
	}
	// Only the directory allocated for this join belongs to us. The
	// caller may pass the shared temporary directory as its parent.
	joined := false
	defer func() {
		if !joined {
			os.RemoveAll(data)
		}
	}()
	cfg.DataDir, cfg.DedicatedWALDir = data, ""
	cfg.NewCluster = false
	cfg.StrictReconfigCheck = true
	cfg.MaxLearners = 1
	first, err := net.Listen("tcp", peer)
	if err != nil {
		return nil, err
	}
	second, err := net.Listen("tcp", next)
	if err != nil {
		first.Close()
		return nil, err
	}
	api, err := net.Listen("tcp", client)
	if err != nil {
		first.Close()
		second.Close()
		return nil, err
	}
	s, err := etcdserver.NewServer(cfg)
	if err != nil {
		first.Close()
		second.Close()
		api.Close()
		return nil, err
	}
	s.Start()
	h := &http.Server{Handler: etcdhttp.NewPeerHandler(lg, s)}
	go h.Serve(first)
	go h.Serve(second)
	select {
	case <-ctx.Done():
		h.Close()
		api.Close()
		s.HardStop()
		return nil, ctx.Err()
	case <-s.ReadyNotify():
	}
	gs := v3rpc.Server(s, nil, nil, grpc.KeepaliveEnforcementPolicy(keepalive.EnforcementPolicy{
		MinTime: 5 * time.Second,
	}))
	go gs.Serve(api)
	joined = true
	return func() {
		gs.Stop()
		h.Close()
		s.HardStop()
		os.RemoveAll(data)
	}, nil
}

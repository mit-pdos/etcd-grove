// Package readproxy runs a KV client and its read proxy on separate machines.
package readproxy

import (
	"context"
	"net"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/proxy/grpcproxy"
	"go.uber.org/zap"
	"google.golang.org/grpc"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/kvremote"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
	"github.com/mit-pdos/etcd-grove/examples/lib/txnwork"
)

// readProxy sits below Ordered and Namespaced. Both wrappers use Do for
// reads. A transaction stays on its member connection as a single operation.
type readProxy struct {
	clientv3.KV
	reads clientv3.KV
}

func (p *readProxy) Do(ctx context.Context, op clientv3.Op) (clientv3.OpResponse, error) {
	if op.IsGet() && !op.IsSerializable() {
		return p.reads.Do(ctx, op)
	}
	return p.KV.Do(ctx, op)
}

// Serve runs the real KV proxy on its own gRPC server.
func Serve(addr string, eps []string) {
	cli, err := etcdstart.NewClients(eps, zap.NewNop())
	if err != nil {
		return
	}
	kv, _ := grpcproxy.NewKvProxy(cli)
	gs := grpc.NewServer()
	pb.RegisterKVServer(gs, kv)
	lis, err := net.Listen("tcp", addr)
	if err != nil {
		return
	}
	gs.Serve(lis)
}

// Node keeps one ordering check for the whole history of client c.
func Node(c int, addr string, eps []string, proxy string) {
	cli, err := etcdstart.NewClients(eps, zap.NewNop())
	if err != nil {
		return
	}
	reader, err := etcdstart.NewClient(proxy, zap.NewNop())
	if err != nil {
		return
	}
	cli.KV = kvremote.Ordered(c, &readProxy{KV: cli.KV, reads: reader.KV})
	newClient := func(int) any { return cli }
	op := func(sys any, in any) any {
		return txnwork.Call(sys.(*clientv3.Client), in)
	}
	remote.ServeClient(c, addr, newClient, op, kvremote.Codec(), kvremote.Attempt)
}

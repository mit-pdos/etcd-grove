package axservestop

import (
	"context"
	"net"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/keepalive"
	healthpb "google.golang.org/grpc/health/grpc_health_v1"
)

// Server options that Stop reads, and a Stop called by a handler that is still running.
func TestStopOptions(t *testing.T) {
	for _, byHandler := range []bool{false, true} {
		for i, o := range [][]grpc.ServerOption{nil, {grpc.NumStreamWorkers(4)}, {grpc.WaitForHandlers(true)}, {grpc.KeepaliveParams(keepalive.ServerParameters{Time: time.Second})}} {
			if byHandler && i == 2 {
				continue // Stop then waits for its own caller: it blocks for ever, and does not panic
			}
			for n := 0; n < 50; n++ {
				in, served, out := make(chan bool), make(chan bool), make(chan bool)
				var gs *grpc.Server
				h := func(_ any, s grpc.ServerStream) error {
					defer close(out)
					in <- true
					<-served
					if byHandler {
						gs.Stop()
					}
					return s.SendMsg(new(healthpb.HealthCheckResponse))
				}
				gs = grpc.NewServer(append(o, grpc.UnknownServiceHandler(h))...)
				l, err := net.Listen("tcp", "127.0.0.1:0")
				must(err)
				errc := make(chan error, 1)
				go func() { errc <- gs.Serve(l) }()
				c, err := grpc.NewClient(l.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
				must(err)
				_, err = c.NewStream(context.Background(), &grpc.StreamDesc{ClientStreams: true, ServerStreams: true}, "/x.Y/Z")
				must(err)
				<-in
				l.Close()
				<-errc
				close(served)
				if !byHandler {
					gs.Stop()
				}
				<-out
				c.Close()
			}
		}
	}
}

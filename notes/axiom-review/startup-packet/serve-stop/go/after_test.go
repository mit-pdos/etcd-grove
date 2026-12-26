package axservestop

import (
	"context"
	"fmt"
	"net"
	"sync"
	"testing"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	healthpb "google.golang.org/grpc/health/grpc_health_v1"
)

// What a handler that still runs sees after Stop: errors of the types a lost connection gives, no panic.
func TestHandlerAfterStop(t *testing.T) {
	var mu sync.Mutex
	seen := map[string]int{}
	for i := 0; i < 200; i++ {
		in, stopped, out := make(chan bool), make(chan bool), make(chan bool)
		gs := grpc.NewServer(grpc.UnknownServiceHandler(func(_ any, s grpc.ServerStream) error {
			in <- true
			<-stopped
			for j := 0; j < 3; j++ {
				r, w := s.RecvMsg(new(healthpb.HealthCheckRequest)), s.SendMsg(new(healthpb.HealthCheckResponse))
				mu.Lock()
				seen[fmt.Sprintf("Recv %T %v", r, r)]++
				seen[fmt.Sprintf("Send %T %v", w, w)]++
				seen[fmt.Sprintf("ctx %v", s.Context().Err())]++
				mu.Unlock()
			}
			close(out)
			return nil
		}))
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
		gs.Stop()
		close(stopped)
		<-out
		c.Close()
	}
	for k, n := range seen {
		fmt.Println(n, k)
	}
}

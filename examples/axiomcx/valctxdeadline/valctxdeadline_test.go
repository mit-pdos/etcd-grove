// Package valctxdeadline is the counterexample to the trust-boundary axiom
// context.WithCancelValCtx.wp_core as it stood until 2026-12-28: it said that Deadline() of the
// context that etcd's watch client makes with context.WithCancel(&valCtx{ctx}) returns the zero
// time and false. It returns etcd's zeroTime, time.Unix(0, 0), and false (client/v3/watch.go:271,
// 277). A stream interceptor of the caller's sees that context.
// notes/axiom-review/valctx-deadline.md.
package valctxdeadline

import (
	"context"
	"testing"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"
	"google.golang.org/grpc"
)

func TestWatchCtxDeadline(t *testing.T) {
	type dl struct {
		t  time.Time
		ok bool
	}
	seen := make(chan dl, 1)
	// The interceptor runs before the stream needs a connection: no server.
	see := func(ctx context.Context, desc *grpc.StreamDesc, cc *grpc.ClientConn, method string,
		streamer grpc.Streamer, opts ...grpc.CallOption) (grpc.ClientStream, error) {
		d, ok := ctx.Deadline()
		select {
		case seen <- dl{d, ok}:
		default:
		}
		<-ctx.Done()
		return nil, ctx.Err()
	}
	cli, err := clientv3.New(clientv3.Config{
		Endpoints:   []string{"127.0.0.1:1"},
		DialOptions: []grpc.DialOption{grpc.WithChainStreamInterceptor(see)},
	})
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	go cli.Watch(ctx, "k") // blocks until the stream is open
	select {
	case d := <-seen:
		if d.ok {
			t.Errorf("Deadline() reports a deadline, %v", d.t)
		}
		if d.t.Equal(time.Time{}) || !d.t.Equal(time.Unix(0, 0)) {
			t.Errorf("Deadline() returns the time %v, want time.Unix(0, 0)", d.t)
		}
		t.Logf("Deadline() = %v, %v (zero time: %v)", d.t, d.ok, d.t.IsZero())
	case <-time.After(5 * time.Second):
		t.Fatal("no stream was opened")
	}
}

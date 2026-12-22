package clientclose

// `Client.Close` over its body (#102 item 12), checked on the real grpc and etcd at the pins: what `grpcInit`
// says of `ErrClientConnClosing` since then (`statusErrOk`, Proof/go_etcd_io/etcd/cache/v3/Base.lean), clause by
// clause; what grpc's `ClientConn.Close` returns; clientv3's `Client.Close` called concurrently and again, beside
// a watch and a keep-alive; and the clients outside the spec's premise `clientCloseAt` (no Watcher, Lease or
// connection; the zero Client).

import (
	"context"
	"errors"
	"reflect"
	"sync"
	"testing"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.uber.org/zap"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
)

// grpcInit's new fact, statusErrOk ErrClientConnClosing, clause by clause.
func TestErrClientConnClosing(t *testing.T) {
	e := grpc.ErrClientConnClosing
	if e == nil {
		t.Fatal("nil")
	}
	typ := reflect.TypeOf(e)
	se, ok := e.(interface{ GRPCStatus() *status.Status })
	if !ok || se.GRPCStatus() == nil {
		t.Fatal("GRPCStatus")
	}
	s, ok := status.FromError(e)
	if !ok || s.Code() != codes.Canceled {
		t.Fatal(s, ok)
	}
	msg := e.Error()
	for i := 0; i < 1000; i++ {
		if e.Error() != msg || se.GRPCStatus().Message() != s.Message() {
			t.Fatal("unstable")
		}
	}
	if _, f := typ.MethodByName("Format"); f {
		t.Fatal("Format")
	}
	if errors.Unwrap(e) != nil {
		t.Fatal("not a leaf")
	}
	is := e.(interface{ Is(error) bool })
	if !is.Is(status.Error(codes.Canceled, s.Message())) || is.Is(status.Error(codes.Canceled, "x")) || is.Is(errors.New(msg)) || is.Is(nil) {
		t.Fatal("Is")
	}
	t.Logf("%v %q %v", typ, msg, s.Code())
}

func TestConnClose(t *testing.T) {
	cc, err := grpc.NewClient("passthrough:///127.0.0.1:1", grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	if err := cc.Close(); err != nil {
		t.Fatal(err)
	}
	if err := cc.Close(); err != grpc.ErrClientConnClosing {
		t.Fatal(err)
	}
}

// Client.Close and lessor.Close: concurrent and repeated, beside a watch and a keep-alive.
func TestClientClose(t *testing.T) {
	c, err := clientv3.New(clientv3.Config{Endpoints: []string{"127.0.0.1:1"}, Logger: zap.NewNop()})
	if err != nil {
		t.Fatal(err)
	}
	go func() {
		for range c.Watch(context.Background(), "k") {
		}
	}()
	if _, err := c.KeepAlive(context.Background(), 7); err != nil {
		t.Fatal(err)
	}
	time.Sleep(50 * time.Millisecond)
	var wg sync.WaitGroup
	for i := 0; i < 32; i++ {
		wg.Add(1)
		go func() { defer wg.Done(); _ = c.Close() }()
	}
	done := make(chan struct{})
	go func() { wg.Wait(); close(done) }()
	select {
	case <-done:
	case <-time.After(20 * time.Second):
		t.Fatal("Close hangs")
	}
	t.Logf("again: %v; Lease.Close: %v", c.Close(), c.Lease.Close())
}

// Fields Close compares with nil (outside clientCloseAt's premise): no Watcher, Lease or conn.
func TestClientCloseNilFields(t *testing.T) {
	c := clientv3.NewCtxClient(context.Background())
	if c.Watcher != nil || c.Lease != nil || c.ActiveConnection() != nil {
		t.Fatal("set")
	}
	t.Logf("%v; %v", c.Close(), c.Close())
	func() {
		defer func() { t.Logf("zero Client: panics: %v", recover()) }()
		_ = (&clientv3.Client{}).Close()
	}()
}

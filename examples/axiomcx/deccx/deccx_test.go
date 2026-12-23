package deccx

import (
	"context"
	"fmt"
	"net"
	"os"
	"os/exec"
	"strings"
	"testing"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

func run(t *testing.T, h func(any, context.Context, func(any) error, grpc.UnaryServerInterceptor) (any, error), n int, opts ...grpc.ServerOption) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer(opts...)
	s.RegisterService(&grpc.ServiceDesc{ServiceName: "S", HandlerType: (*any)(nil),
		Methods: []grpc.MethodDesc{{MethodName: "M", Handler: h}}}, struct{}{})
	go s.Serve(lis)
	c, err := grpc.NewClient("passthrough:///"+lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	for i := 0; i < n; i++ {
		out := new(wrapperspb.StringValue)
		err := c.Invoke(context.Background(), "/S/M", wrapperspb.String(Msg), out)
		if i == 0 {
			fmt.Printf("client: err=%v\n", err)
		}
	}
	s.GracefulStop()
}

// TestCount recovers and counts, to state how often it fires.
func TestCount(t *testing.T) {
	bad, n := 0, 1000
	run(t, func(srv any, ctx context.Context, dec func(any) error, ic grpc.UnaryServerInterceptor) (r any, e error) {
		defer func() {
			if p := recover(); p != nil {
				bad++
				if bad == 1 {
					fmt.Printf("handler panic: %q\n", p)
				}
				e = context.Canceled
			}
		}()
		return Handler(srv, ctx, dec, ic)
	}, n, grpc.MaxRecvMsgSize(10))
	fmt.Printf("panics: %d of %d calls\n", bad, n)
	if bad == 0 {
		t.Fatal("never fired")
	}
}

// TestControl: without MaxRecvMsgSize the 15-byte request is under the limit: no panic.
func TestControl(t *testing.T) { run(t, Handler, 100) }

// TestCrash: the unrecovered panic, in a process of its own (the panic is on a goroutine of grpc's).
func TestCrash(t *testing.T) {
	if os.Getenv("DECCX_CRASH") != "" {
		run(t, Handler, 1000, grpc.MaxRecvMsgSize(10))
		return
	}
	cmd := exec.Command(os.Args[0], "-test.run=^TestCrash$")
	cmd.Env = append(os.Environ(), "DECCX_CRASH=1")
	out, err := cmd.CombinedOutput()
	if err == nil || !strings.Contains(string(out), "panic: dec returned a message the client never sent") {
		t.Fatalf("no panic: err=%v\n%s", err, out)
	}
}

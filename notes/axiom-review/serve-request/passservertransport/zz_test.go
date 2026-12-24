package zz

import (
	"context"
	"net"
	"os"
	"os/exec"
	"strings"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/internal/transport"
)

type c struct{ net.Conn }

func (c) PassServerTransport(transport.ServerTransport) { panic("PassServerTransport called") }

type l struct{ net.Listener }

func (x l) Accept() (net.Conn, error) {
	k, err := x.Listener.Accept()
	if err != nil {
		return nil, err
	}
	return c{k}, nil
}
func TestPST(t *testing.T) {
	if os.Getenv("CHILD") == "" {
		cmd := exec.Command(os.Args[0], "-test.run=TestPST")
		cmd.Env = append(os.Environ(), "CHILD=1")
		out, err := cmd.CombinedOutput()
		if err == nil || !strings.Contains(string(out), "panic: PassServerTransport called") {
			t.Fatalf("no crash: %v %s", err, out)
		}
		return
	}
	x, _ := net.Listen("tcp", "127.0.0.1:0")
	go grpc.NewServer().Serve(l{x})
	cc, _ := grpc.NewClient(x.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	ctx, f := context.WithTimeout(context.Background(), 3*time.Second)
	defer f()
	cc.Invoke(ctx, "/a/b", nil, nil)
}

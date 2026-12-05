package grpcdifftest_test

import (
	"context"
	"io"
	"net"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
)

// http2Preface is the client connection preface of HTTP/2 (RFC 9113 §3.4), the first 24 bytes a
// gRPC client writes on a connection.
const http2Preface = "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"

// TestDialContextConnects: grpc.DialContext, non-blocking, with no RPC, connects to its target at
// once and writes the client preface (grpc-go: DialContext leaves idleness, the resolver's update
// reaches the balancer, whose SubConn connects; the model: its resolver wrapper's eagerDial,
// models/grpc/model_clientconn.go, #81's F1). The listener is a raw TCP listener (no gRPC server):
// it accepts a connection and reads the preface's 24 bytes. And grpc.NewClient with no RPC stays
// idle: no connection within half a second.
func TestDialContextConnects(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	accepted := make(chan net.Conn, 4)
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			accepted <- c
		}
	}()
	addr := l.Addr().String()

	// NewClient: idle, no connection.
	nc, err := grpc.NewClient(addr, grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	select {
	case c := <-accepted:
		c.Close()
		t.Fatal("NewClient connected with no RPC")
	case <-time.After(500 * time.Millisecond):
	}
	nc.Close()

	// DialContext: connects and writes the preface, with no RPC.
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	//lint:ignore SA1019 DialContext is the API under test
	cc, err := grpc.DialContext(ctx, addr, grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	defer cc.Close()
	var c net.Conn
	select {
	case c = <-accepted:
	case <-time.After(5 * time.Second):
		t.Fatal("DialContext made no connection")
	}
	defer c.Close()
	c.SetReadDeadline(time.Now().Add(5 * time.Second))
	buf := make([]byte, len(http2Preface))
	if _, err := io.ReadFull(c, buf); err != nil {
		t.Fatalf("reading the preface: %v", err)
	}
	if string(buf) != http2Preface {
		t.Fatalf("preface %q", buf)
	}
}

// Package srvwbuf is a counterexample to grpc.Server.Serve's axiom (2026-12-22): a server option its
// premises call neutral makes the server's connection goroutine panic. grpc-go v1.84.0 allocates a
// connection's write buffer when it accepts the connection (internal/transport/http_util.go:337), at the
// length WriteBufferSize gives.
package srvwbuf

import (
	"math"
	"net"

	"google.golang.org/grpc"
)

// Addr is the server's address.
const Addr = "127.0.0.1:7391"

// Main serves no service, and connects once to its own server.
func Main() {
	l, err := net.Listen("tcp", Addr)
	if err != nil {
		return
	}
	gs := grpc.NewServer(grpc.WriteBufferSize(math.MaxInt))
	go func() {
		net.Dial("tcp", Addr)
	}()
	gs.Serve(l)
}

// Package srvbody is the Go evidence for T4 of #85 (notes/axiom-review/http-srvbody.md): the bodies
// of the answers go1.27.3's net/http server makes itself, running no handler, at the statuses of
// `http.srvStatuses` (400, 417, 431, 501, 505). The test (srvbody_test.go) drives a real
// `http.Serve` (Serve_spec's: a zero `http.Server`, a plain TCP listener) into each server-written
// error path of `conn.serve`/`readRequest` (server.go:1035-1090, 2083-2123, 2280-2296) with raw
// requests and records the status and the exact body.
package srvbody

import (
	"net"
	"net/http"
)

// Serve serves h on a fresh loopback listener with http.Serve, and returns its address.
func Serve(h http.Handler) (string, error) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		return "", err
	}
	go http.Serve(l, h)
	return l.Addr().String(), nil
}

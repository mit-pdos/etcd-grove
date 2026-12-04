// Package grpcpri: O-3 attack. Under #84's proposal, httpListenerAt l a P := netListenerOpen l a ∗
// httpProtoAtG a P, with no addrClaim: a program may serve HTTP at any valid address it sets with
// http_set_proto (here HAddr, not in any As). Serve_ok promises the handler □ P.req R of every
// request it is given. P.req R := R.meth ≠ "PRI" meets srvOk (resp := True, rhdr := True) and
// namesOnlyOk (namesOnlyReq is a POST or a GET). grpc.DialContext's spec has no premise on its
// target (beyond a numeric passthrough string), and grpc-go's Dial leaves idle mode at once: its
// transport dials HAddr and writes the HTTP/2 preface "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n", which Go's
// HTTP/1 server (no h2c) parses as a request with method PRI and hands to the handler. The
// handler's goroutine panics. No net extension write is involved: grpc's bytes are outside the
// extension, so the opaque httpCliP P does not constrain them.
//
// Found by the axiom review of #84 S3 (2026-12-04; notes/axiom-review/grpc-preface-anyaddr.md).
// The HTTP case is closed by F2 (approved by coordinator-E, #84 7397025787): http.namesOnlyReq
// admits a PRI too, so every address's HTTP protocol (httpProtoAtG, through Proto.namesOnlyOk)
// admits the preface's request with no premise, and this program's protocol cannot be set. The
// root cause, grpc's model connecting lazily where real grpc sends its preface at DialContext, is
// F1, #81's (#81 7397034428).
package grpcpri

import (
	"context"
	"net"
	"net/http"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
)

const HAddr = "127.0.0.1:23931"

type handler struct{}

func (handler) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	m := r.Method
	go func() {
		if m == "PRI" {
			panic("grpcpri: the handler got a request its address's protocol excludes (PRI)")
		}
	}()
	w.WriteHeader(200)
}

func Main() {
	hl, err := net.Listen("tcp", HAddr)
	if err != nil {
		return
	}
	go http.Serve(hl, handler{})
	//lint:ignore SA1019 DialContext is the axiomatized entry point (grpc.DialContext.spec)
	_, err = grpc.DialContext(context.Background(), HAddr,
		grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		return
	}
	for {
		time.Sleep(time.Hour)
	}
}

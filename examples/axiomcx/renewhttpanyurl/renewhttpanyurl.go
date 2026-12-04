// Package renewhttpanyurl: leasehttp.RenewHTTP's spec has no premise on the URL it posts to, while
// http.Serve_ok promises a handler `□ (H.proto a).req R` of every request at a. A program reserves
// HAddr with a protocol whose requests are GETs, serves a handler that relies on it, and calls
// RenewHTTP at HAddr from a gRPC handler (the only source of the contexts RenewHTTP's premises
// accept: grpcRunCtx). RenewHTTP sends `POST /leases`; the handler's goroutine panics.
//
// Fixed (renewhttp-fix, 2026-12-03; notes/axiom-review/renewhttp-anyurl.md) by http.reserve taking
// P.namesOnlyOk: every registered protocol admits the names-only clients' requests (a POST or GET
// whose header keys are among Content-Type and Authorization) at any path, and streams none of
// them. This program's protocol (P.req R := R.meth = "GET") is not one: it cannot be reserved.
package renewhttpanyurl

import (
	"context"
	"net"
	"net/http"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/grpcdriver/svc"
	"go.etcd.io/etcd/server/v3/lease/leasehttp"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
)

const GAddr = "127.0.0.1:23911"
const HAddr = "127.0.0.1:23912"

// handler: the protocol at HAddr says every request is a GET (P.req R := R.meth = "GET").
type handler struct{}

func (handler) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	m := r.Method
	go func() {
		if m != "GET" {
			panic("renewhttpanyurl: the handler got a request its address's protocol excludes")
		}
	}()
	w.WriteHeader(200)
}

type server struct{}

func (server) Echo(ctx context.Context, m *svc.Msg) (*svc.Msg, error) {
	leasehttp.RenewHTTP(ctx, 1, "http://"+HAddr+"/leases", &http.Transport{})
	return m, nil
}
func (server) Fail(ctx context.Context, m *svc.Msg) (*svc.Msg, error) { return m, nil }
func (server) Meta(ctx context.Context, m *svc.Msg) (*svc.Msg, error) { return m, nil }
func (server) ServerStream(*svc.Msg, grpc.ServerStreamingServer[svc.Msg]) error {
	return nil
}
func (server) ClientStream(grpc.ClientStreamingServer[svc.Msg, svc.Msg]) error { return nil }
func (server) Bidi(grpc.BidiStreamingServer[svc.Msg, svc.Msg]) error           { return nil }

func holdForever() {
	for {
		time.Sleep(time.Hour)
	}
}

func Main() {
	hl, err := net.Listen("tcp", HAddr)
	if err != nil {
		return
	}
	go http.Serve(hl, handler{})

	s := grpc.NewServer()
	svc.RegisterDriverServer(s, server{})
	gl, err := net.Listen("tcp", GAddr)
	if err != nil {
		return
	}
	go s.Serve(gl)

	cc, err := grpc.NewClient("passthrough:///"+GAddr,
		grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		return
	}
	c := svc.NewDriverClient(cc)
	c.Echo(context.Background(), &svc.Msg{Value: "x"})
	holdForever()
}

// Package leasehttpclientdo: the Go check of the axiom review of leasehttp.ClientDo.wp_proof
// (notes/axiom-review/leasehttp-clientdo.md): `(*http.Client).Do` of the client etcd's
// leasehttp.TimeToLiveHTTP and RenewHTTP build (server/lease/leasehttp/http.go), at a request built
// by http.NewRequest, Header.Set and WithContext.
//
// The tests measure the claims of the axiom (redirects, response xor error, the errors and
// errors.Is with lease.ErrLeaseNotFound, the context keys net/http reads) and run three programs
// that panic in Go and whose no-panic triple the axiom as drafted would prove:
//
//   - MainStreamErr (form 1, a streamed body): the body's reader fails with
//     lease.ErrLeaseNotFound; Do returns a *url.Error wrapping it, which the post's
//     `notLeaseNotFound` says errors.Is does not find;
//   - MainStreamClose (form 1, a streamed body): the body's reader has a Close method that
//     panics; net/http's transport calls it (transfer.go's writeBody) in its writeLoop goroutine;
//   - MainRawAddr (form 2, names-only): the request goes to an address served by a raw TCP
//     program whose net protocol says its dialers write only "HELO"; that program reads Do's
//     "POST ..." and panics.
package leasehttpclientdo

import (
	"bytes"
	"context"
	"errors"
	"io"
	"net"
	"net/http"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/grpcdriver/svc"
	"go.etcd.io/etcd/client/pkg/v3/transport"
	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api/rafthttp"
	"go.etcd.io/etcd/server/v3/lease"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
)

// NewClient is leasehttp's client, as TimeToLiveHTTP and RenewHTTP build it (http.go:179-184,
// 242-247).
func NewClient(rt http.RoundTripper) *http.Client {
	return &http.Client{
		Transport: rt,
		CheckRedirect: func(req *http.Request, via []*http.Request) error {
			return http.ErrUseLastResponse
		},
	}
}

// Post is leasehttp's request and call: NewRequest, WithContext, Header.Set, Do; extra headers
// after Content-Type.
func Post(ctx context.Context, rt http.RoundTripper, url string, body io.Reader, extra map[string]string) (*http.Response, error) {
	req, err := http.NewRequest(http.MethodPost, url, body)
	if err != nil {
		return nil, err
	}
	req = req.WithContext(ctx)
	req.Header.Set("Content-Type", "application/protobuf")
	for k, v := range extra {
		req.Header.Set(k, v)
	}
	return NewClient(rt).Do(req)
}

// peerURL: "http://addr" ++ path built as a proof can use it with NewRequest_spec: a peer URL
// parsed by types.NewURLs (urlHostOk of its host), its Path set, and url.URL.String (urlOf).
func peerURL(addr, path string) string {
	us, err := types.NewURLs([]string{"http://" + addr})
	if err != nil {
		return ""
	}
	u := us[0]
	u.Path = path
	return u.String()
}

// errReader: a streamed body whose Read fails with lease.ErrLeaseNotFound (streamReaderOk allows a
// Read to return any error).
type errReader struct{}

func (errReader) Read(p []byte) (int, error) { return 0, lease.ErrLeaseNotFound }

// panicCloser: a streamed body that reads "abc" then io.EOF, and whose Close panics. Its Read meets
// streamReaderOk; nothing in the HTTP boundary specifies a request body's Close.
type panicCloser struct{ done bool }

func (r *panicCloser) Read(p []byte) (int, error) {
	if r.done || len(p) < 3 {
		return 0, io.EOF
	}
	r.done = true
	copy(p, "abc")
	return 3, nil
}

func (r *panicCloser) Close() error {
	panic("leasehttpclientdo: the request body's Close")
}

// The addresses of the three programs.
const (
	GAddr1 = "127.0.0.1:23921"
	HAddr1 = "127.0.0.1:23922"
	GAddr2 = "127.0.0.1:23923"
	HAddr2 = "127.0.0.1:23924"
	GAddr3 = "127.0.0.1:23925"
	RAddr3 = "127.0.0.1:23926"
)

// readAllHandler: a handler that reads the request's body, then answers 200. The protocol the
// programs set at their HTTP address: req R _ := True, resp := True, streamed R := the request has
// an "X-Stream" header (not a names-only request: Proto.namesOnlyOk holds), sreq := True.
type readAllHandler struct{}

func (readAllHandler) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	io.ReadAll(r.Body)
	w.WriteHeader(200)
}

// echoServer: a gRPC service whose Echo runs f on its run context (the only contexts with
// v3rpc.ctxCauseOk in the model: grpcRunCtx).
type echoServer struct{ f func(ctx context.Context) }

func (s echoServer) Echo(ctx context.Context, m *svc.Msg) (*svc.Msg, error) {
	s.f(ctx)
	return m, nil
}
func (echoServer) Fail(ctx context.Context, m *svc.Msg) (*svc.Msg, error) { return m, nil }
func (echoServer) Meta(ctx context.Context, m *svc.Msg) (*svc.Msg, error) { return m, nil }
func (echoServer) ServerStream(*svc.Msg, grpc.ServerStreamingServer[svc.Msg]) error {
	return nil
}
func (echoServer) ClientStream(grpc.ClientStreamingServer[svc.Msg, svc.Msg]) error { return nil }
func (echoServer) Bidi(grpc.BidiStreamingServer[svc.Msg, svc.Msg]) error           { return nil }

// runInGrpc serves echoServer{f} at gaddr and calls Echo once: f runs on a gRPC run context.
func runInGrpc(gaddr string, f func(ctx context.Context)) {
	s := grpc.NewServer()
	svc.RegisterDriverServer(s, echoServer{f})
	gl, err := net.Listen("tcp", gaddr)
	if err != nil {
		return
	}
	go s.Serve(gl)
	cc, err := grpc.NewClient("passthrough:///"+gaddr,
		grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		return
	}
	svc.NewDriverClient(cc).Echo(context.Background(), &svc.Msg{Value: "x"})
}

func serveHTTP(addr string) bool {
	hl, err := net.Listen("tcp", addr)
	if err != nil {
		return false
	}
	go http.Serve(hl, readAllHandler{})
	return true
}

// MainStreamErr: form 1 (at a protocol), a streamed body whose reader fails with
// lease.ErrLeaseNotFound. Do's error wraps it; the post's notLeaseNotFound says errors.Is does not
// find it, so the proof discharges the panic.
func MainStreamErr() {
	if !serveHTTP(HAddr1) {
		return
	}
	rt, err := rafthttp.NewRoundTripper(transport.TLSInfo{}, time.Second)
	if err != nil {
		return
	}
	runInGrpc(GAddr1, func(ctx context.Context) {
		resp, err := Post(ctx, rt, peerURL(HAddr1, "/x"), errReader{}, map[string]string{"X-Stream": "1"})
		if err != nil {
			if errors.Is(err, lease.ErrLeaseNotFound) {
				panic("leasehttpclientdo: Do's error is lease.ErrLeaseNotFound")
			}
			return
		}
		resp.Body.Close()
	})
}

// MainStreamClose: form 1, a streamed body whose Close panics; the transport's writeLoop closes it.
func MainStreamClose() {
	if !serveHTTP(HAddr2) {
		return
	}
	rt, err := rafthttp.NewRoundTripper(transport.TLSInfo{}, time.Second)
	if err != nil {
		return
	}
	runInGrpc(GAddr2, func(ctx context.Context) {
		resp, err := Post(ctx, rt, peerURL(HAddr2, "/x"), &panicCloser{}, map[string]string{"X-Stream": "1"})
		if err == nil {
			resp.Body.Close()
		}
	})
	time.Sleep(time.Second)
}

// MainRawAddr: form 2 (names-only), to an address a raw TCP program serves; its protocol (the net
// extension's addrProto RAddr3 P Q, P cn ext := ext = "HELO") says its dialers write "HELO".
func MainRawAddr() {
	rl, err := net.Listen("tcp", RAddr3)
	if err != nil {
		return
	}
	go func() {
		for {
			c, err := rl.Accept()
			if err != nil {
				return
			}
			go func() {
				buf := make([]byte, 4)
				n, _ := c.Read(buf)
				if !bytes.HasPrefix([]byte("HELO"), buf[:n]) {
					panic("leasehttpclientdo: the raw server read bytes its protocol excludes")
				}
				c.Close()
			}()
		}
	}()
	runInGrpc(GAddr3, func(ctx context.Context) {
		resp, err := Post(ctx, &http.Transport{}, peerURL(RAddr3, "/leases"), bytes.NewBuffer([]byte{8, 1}), nil)
		if err == nil {
			resp.Body.Close()
		}
	})
	time.Sleep(time.Second)
}

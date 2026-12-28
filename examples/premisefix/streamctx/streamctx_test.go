// Package streamctx checks the claims of the trusted texts of k8s 7f-4 (notes/k8s-7f4-freeze.md §2)
// about grpc's stream handler contexts and the specs a require-leader stream handler's context
// reaches, at the pins (grpc v1.84.0, go-grpc-middleware v2.3.4 / providers/prometheus v1.1.0,
// otelgrpc v0.71.0, etcd's fork):
//
//   - T-a (TestRunCtxChain): the context a stream handler's ServerStream returns is a chain of
//     *context.valueCtx, *context.cancelCtx and *context.timerCtx links over Background(), which
//     context.value() walks, so the chain form of its library values (ctxValue) holds; with and
//     without TLS, otelgrpc's stats handler, a client deadline and grpc-prometheus's interceptor;
//     no link is at one of the keys net/http's client reads (T-h0, http.netCtxOkC), through Serve
//     and through ServeHTTP; nor in a unary handler's context (TestRunCtxChainUnary, T-h6's
//     grpcRunCtx clause). The unary handler sees the client's metadata as incoming only. There
//     is no link at grpc's outgoing key all the way to Background() (#102, outgoingCtxOkC).
//     (#101 item 7, srvRawStreamIs's chain-form TraceKey conjunct) No link is at
//     etcd's traceutil.TraceKey and ctx.Value(traceutil.TraceKey{}) is nil at the handler's context, in
//     every configuration above and through a real etcd server's stream interceptor chain
//     (embed.StartEtcd, a stream service registered by cfg.ServiceRegister behind etcd's
//     grpc-prometheus and newStreamInterceptor, the client requiring a leader: the handler's context is
//     etcd's *v3rpc.cancellableContext over a WithCancel child of grpc's run context).
//   - T-b, as revised (TestIncomingOfValue; Revision 1 of the freeze note, B1): a *cancelCtx has
//     its parent's incoming metadata (metadata.incomingOf_cancelCtx), and etcd's require-leader
//     wrapper (*cancellableContext) its embedded context's (v3rpc.incomingOf_cancellableContext),
//     after its Cancel(ErrGRPCNoLeader) too; also a context whose Done, Err and Deadline panic and a
//     WithValue child. metadata.FromIncomingContext reads only Value(mdIncomingKey{}).
//   - T-c (TestRawStreamKey): the ServerStream an interceptor or handler receives is a pointer (grpc's
//     *serverStream, prometheus's *monitoredServerStream), a comparable map key, alone or in a
//     struct beside a pointer (etcd's serverStreamWithCtx); with and without otelgrpc's stats
//     handler, through Serve and ServeHTTP.
//   - T-f (TestRenewHTTPErrTiming): leasehttp.RenewHTTP over a *http.Transport calls the context's
//     Err() only once Done is closed (a context whose Err panics before Done is fine), and returns
//     an error when it is cancelled with an Err() of ErrGRPCNoLeader; on a context already
//     cancelled when it is called, Err() is called (on the caller's goroutine) and a *url.Error is
//     returned.
//   - T-h/T-j (TestWithTimeoutWeak, TestNoLeaderTyped, TestRenewHTTPWeakChild): context.WithTimeout
//     over etcd's wrapper (v3rpc.wp_WithTimeout_srv): the child stores ErrGRPCNoLeader when the
//     wrapper was already cancelled, else registers with the wrapper's embedded *cancelCtx; RenewHTTP
//     over the child (v3rpc.ctxDoneErr) returns, live and done. What ctxDoneErr must exclude:
//     TestRenewHTTPValuePanics (T-h0, a Value panic at httptrace's key), TestRenewHTTPNilCancelCtxPanics
//     (T-h5, a nil *cancelCtx at &cancelCtxKey: hence context.madeCancelCtx) and
//     TestRenewHTTPAfterFuncPanics (T-j, no *cancelCtx found and a panicking AfterFunc: hence
//     ctxDoneErr keeps #HParentCC).
//   - T-k (TestRunCtxChain, TestRunCtxChainUnary, TestRunCtxEnds, TestRunCtxServerDeadline,
//     TestCauseCancellable): context.Cause of grpc's run
//     context, once the call ends, is a context error (grpcRunCtx's v3rpc.ctxStdCause); of etcd's
//     wrapper and of WithTimeout/WithCancelCause/WithValue children of it, nil, a context error or
//     ErrGRPCNoLeader at every point (proved: v3rpc.ctxCauseOk_cc, v3rpc.wp_WithTimeout_srv's post).
//     TestRenewHTTPCausePanics: what ctxCauseOk excludes (a WithDeadlineCause cause).
package streamctx

import (
	"context"
	"crypto/tls"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"net/url"
	"os"
	"reflect"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
	"unsafe"

	grpcprom "github.com/grpc-ecosystem/go-grpc-middleware/providers/prometheus"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	"go.etcd.io/etcd/pkg/v3/traceutil"
	"go.etcd.io/etcd/server/v3/embed"
	"go.etcd.io/etcd/server/v3/lease"
	"go.etcd.io/etcd/server/v3/lease/leasehttp"
	"go.opentelemetry.io/contrib/instrumentation/google.golang.org/grpc/otelgrpc"
	sdktrace "go.opentelemetry.io/otel/sdk/trace"
	oteltrace "go.opentelemetry.io/otel/trace"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/metadata"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/emptypb"
)

var streamDesc = grpc.StreamDesc{StreamName: "S", ServerStreams: true, ClientStreams: true}

// startServer serves the bidirectional stream t.S/S with the handler h on localhost.
func startServer(t *testing.T, opts []grpc.ServerOption, h grpc.StreamHandler) *grpc.ClientConn {
	t.Helper()
	s := grpc.NewServer(opts...)
	s.RegisterService(&grpc.ServiceDesc{
		ServiceName: "t.S",
		HandlerType: (*any)(nil),
		Streams:     []grpc.StreamDesc{{StreamName: "S", Handler: h, ServerStreams: true, ClientStreams: true}},
	}, struct{}{})
	return serveTCP(t, s)
}

func serveTCP(t *testing.T, s *grpc.Server) *grpc.ClientConn {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go s.Serve(l)
	t.Cleanup(s.Stop)
	cc, err := grpc.NewClient(l.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { cc.Close() })
	return cc
}

// startServerHTTP is startServer through grpc's ServeHTTP (an HTTP/2 TLS httptest server), the
// path etcd takes when it serves gRPC and HTTP on one port (cmux with TLS).
func startServerHTTP(t *testing.T, opts []grpc.ServerOption, h grpc.StreamHandler) *grpc.ClientConn {
	t.Helper()
	s := grpc.NewServer(opts...)
	s.RegisterService(&grpc.ServiceDesc{
		ServiceName: "t.S",
		HandlerType: (*any)(nil),
		Streams:     []grpc.StreamDesc{{StreamName: "S", Handler: h, ServerStreams: true, ClientStreams: true}},
	}, struct{}{})
	return serveHTTP(t, s)
}

func serveHTTP(t *testing.T, s *grpc.Server) *grpc.ClientConn {
	t.Helper()
	hs := httptest.NewUnstartedServer(s)
	hs.EnableHTTP2 = true
	hs.StartTLS()
	t.Cleanup(hs.Close)
	cc, err := grpc.NewClient(hs.Listener.Addr().String(),
		grpc.WithTransportCredentials(credentials.NewTLS(&tls.Config{InsecureSkipVerify: true})))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { cc.Close() })
	return cc
}

// runStream opens t.S/S with outgoing metadata (and a deadline if dl) and waits for the handler.
func runStream(t *testing.T, cc *grpc.ClientConn, dl bool) {
	t.Helper()
	ctx := metadata.AppendToOutgoingContext(context.Background(), "token", "x", "hasleader", "true")
	if dl {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, time.Minute)
		defer cancel()
	}
	cs, err := cc.NewStream(ctx, &streamDesc, "/t.S/S")
	if err != nil {
		t.Fatal(err)
	}
	if err := cs.RecvMsg(new(emptypb.Empty)); err != io.EOF {
		t.Fatalf("stream: %v", err)
	}
}

// field reads the (possibly unexported) field name of the struct v.
func field(v reflect.Value, name string) (reflect.Value, bool) {
	f := v.FieldByName(name)
	if !f.IsValid() {
		return f, false
	}
	return reflect.NewAt(f.Type(), unsafe.Pointer(f.UnsafeAddr())).Elem(), true
}

// chain lists the dynamic types of ctx's links, following the parent of each link of a type
// context.value() special-cases; it stops at the first link of another type.
func chain(ctx context.Context) []string {
	var tys []string
	for ctx != nil {
		ty := fmt.Sprintf("%T", ctx)
		tys = append(tys, ty)
		v := reflect.ValueOf(ctx)
		switch ty {
		case "*context.valueCtx", "*context.cancelCtx":
			p, _ := field(v.Elem(), "Context")
			ctx, _ = p.Interface().(context.Context)
		case "*context.timerCtx":
			cc, _ := field(v.Elem(), "cancelCtx")
			p, _ := field(cc, "Context")
			ctx, _ = p.Interface().(context.Context)
		default:
			return tys
		}
	}
	return tys
}

// chainKeys lists the dynamic types of the keys of ctx's *context.valueCtx links (as chain walks).
func chainKeys(ctx context.Context) []string {
	var tys []string
	for ctx != nil {
		v := reflect.ValueOf(ctx)
		switch fmt.Sprintf("%T", ctx) {
		case "*context.valueCtx":
			k, _ := field(v.Elem(), "key")
			tys = append(tys, fmt.Sprintf("%T", k.Interface()))
			p, _ := field(v.Elem(), "Context")
			ctx, _ = p.Interface().(context.Context)
		case "*context.cancelCtx":
			p, _ := field(v.Elem(), "Context")
			ctx, _ = p.Interface().(context.Context)
		case "*context.timerCtx":
			cc, _ := field(v.Elem(), "cancelCtx")
			p, _ := field(cc, "Context")
			ctx, _ = p.Interface().(context.Context)
		default:
			return tys
		}
	}
	return tys
}

// netKeyTys are the key types net/http's client reads (Addendum T-h0, http.netCtxOkC).
var netKeyTys = map[string]bool{"httptrace.clientEventContextKey": true, "nettrace.TraceKey": true,
	"nettrace.LookupIPAltResolverKey": true}

var chainTys = map[string]bool{"*context.valueCtx": true, "*context.cancelCtx": true,
	"*context.timerCtx": true, "context.backgroundCtx": true}

func TestRunCtxChain(t *testing.T) {
	for _, viaHTTP := range []bool{false, true} {
		for _, prom := range []bool{false, true} {
			for _, otel := range []bool{false, true} {
				for _, dl := range []bool{false, true} {
					name := fmt.Sprintf("http=%v prom=%v otel=%v deadline=%v", viaHTTP, prom, otel, dl)
					start := startServer
					if viaHTTP {
						start = startServerHTTP
					}
					var opts []grpc.ServerOption
					if prom {
						opts = append(opts, grpc.ChainStreamInterceptor(grpcprom.NewServerMetrics().StreamServerInterceptor()))
					}
					if otel {
						opts = append(opts, grpc.StatsHandler(otelgrpc.NewServerHandler(
							otelgrpc.WithTracerProvider(sdktrace.NewTracerProvider()))))
					}
					got := make(chan []string, 1)
					keys := make(chan []string, 1)
					ctxs := make(chan context.Context, 1)
					traceVal := make(chan any, 1)
					cc := start(t, opts, func(_ any, ss grpc.ServerStream) error {
						got <- chain(ss.Context())
						keys <- chainKeys(ss.Context())
						traceVal <- ss.Context().Value(traceutil.TraceKey{})
						ctxs <- ss.Context()
						return nil
					})
					runStream(t, cc, dl)
					checkCauseAfter(t, name, <-ctxs)
					tys := <-got
					for _, k := range <-keys {
						if netKeyTys[k] {
							t.Errorf("%s: a link at net/http's key %s", name, k)
						}
						if k == traceKeyTy {
							t.Errorf("%s: a link at etcd's key %s", name, k)
						}
					}
					if v := <-traceVal; v != nil {
						t.Errorf("%s: Value(traceutil.TraceKey{}) = %#v, want nil", name, v)
					}
					if tys[len(tys)-1] != "context.backgroundCtx" {
						t.Errorf("%s: chain does not end at Background(): %v", name, tys)
					}
					for _, ty := range tys {
						if !chainTys[ty] {
							t.Errorf("%s: link of type %s: %v", name, ty, tys)
						}
					}
					t.Logf("%s: %v", name, tys)
				}
			}
		}
	}
}

// traceKeyTy is etcd's trace key's type as chainKeys prints it (srvRawStreamIs's TraceKey conjunct).
const traceKeyTy = "traceutil.TraceKey"

// TestRunCtxChainEtcdInterceptor is TestRunCtxChain through a real etcd server's stream
// interceptors (part of TestRunCtxChain's evidence for srvRawStreamIs's TraceKey conjunct, #101
// item 7): a stream service registered on etcd's own grpc.Server (embed's cfg.ServiceRegister, so
// behind etcd's chain: grpc-prometheus's interceptor and v3rpc.newStreamInterceptor), called with
// etcd's require-leader metadata, sees etcd's *v3rpc.cancellableContext, whose Value walks into
// grpc's run context; Value(traceutil.TraceKey{}) is nil there, and no link of the run context's
// chain under it is at etcd's key.
//
// Not exercised: etcd's distributed tracing (embed's EnableDistributedTracing, which adds otelgrpc's
// stats handler). The deployment does not enable it; if it ever does, this test must cover it then
// (coordinator-E, #101 7913860451).
func TestRunCtxChainEtcdInterceptor(t *testing.T) {
	type seen struct {
		ty    string
		val   any
		inner []string
		keys  []string
	}
	got := make(chan seen, 1)
	h := func(_ any, ss grpc.ServerStream) error {
		ctx := ss.Context()
		s := seen{ty: fmt.Sprintf("%T", ctx), val: ctx.Value(traceutil.TraceKey{})}
		// the wrapper embeds a WithCancel child of grpc's run context (newCancellableContext)
		if inner, ok := field(reflect.ValueOf(ctx).Elem(), "Context"); ok {
			if ic, ok := inner.Interface().(context.Context); ok {
				s.inner, s.keys = chain(ic), chainKeys(ic)
			}
		}
		got <- s
		return nil
	}
	cfg := embed.NewConfig()
	cfg.Dir = t.TempDir()
	cfg.Logger = "zap"
	cfg.LogLevel = "error"
	cfg.LogOutputs = []string{"stderr"}
	var urls []url.URL
	for i := 0; i < 2; i++ {
		u, _ := url.Parse(fmt.Sprintf("unix://localhost:%d%06d", os.Getpid(), 700+i))
		urls = append(urls, *u)
	}
	cfg.ListenClientUrls, cfg.AdvertiseClientUrls = urls[:1], urls[:1]
	cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = urls[1:], urls[1:]
	cfg.InitialCluster = "default=" + urls[1].String()
	cfg.ServiceRegister = func(s *grpc.Server) {
		s.RegisterService(&grpc.ServiceDesc{
			ServiceName: "t.S",
			HandlerType: (*any)(nil),
			Streams:     []grpc.StreamDesc{{StreamName: "S", Handler: h, ServerStreams: true, ClientStreams: true}},
		}, struct{}{})
	}
	e, err := embed.StartEtcd(cfg)
	if err != nil {
		t.Fatal(err)
	}
	defer e.Close()
	select {
	case <-e.Server.ReadyNotify():
	case <-time.After(30 * time.Second):
		t.Fatal("server not ready")
	}
	addr := e.Clients[0].Addr()
	cc, err := grpc.NewClient("passthrough:///etcd", grpc.WithTransportCredentials(insecure.NewCredentials()),
		grpc.WithContextDialer(func(ctx context.Context, _ string) (net.Conn, error) {
			return (&net.Dialer{}).DialContext(ctx, addr.Network(), addr.String())
		}))
	if err != nil {
		t.Fatal(err)
	}
	defer cc.Close()
	// the cluster version (V3rpcCapability) and the leader come shortly after ready: retry until the
	// interceptor lets the stream through
	deadline := time.Now().Add(30 * time.Second)
	for {
		ctx := metadata.AppendToOutgoingContext(context.Background(),
			rpctypes.MetadataRequireLeaderKey, rpctypes.MetadataHasLeader)
		cs, err := cc.NewStream(ctx, &streamDesc, "/t.S/S")
		if err == nil {
			err = cs.RecvMsg(new(emptypb.Empty))
		}
		if err == io.EOF {
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("stream through etcd's interceptors: %v", err)
		}
		time.Sleep(100 * time.Millisecond)
	}
	s := <-got
	if s.ty != "*v3rpc.cancellableContext" {
		t.Errorf("handler's context is a %s, want etcd's *v3rpc.cancellableContext", s.ty)
	}
	if s.val != nil {
		t.Errorf("Value(traceutil.TraceKey{}) = %#v, want nil", s.val)
	}
	if len(s.inner) == 0 || s.inner[0] != "*context.cancelCtx" || s.inner[len(s.inner)-1] != "context.backgroundCtx" {
		t.Errorf("wrapper's embedded context's chain: %v", s.inner)
	}
	for _, ty := range s.inner {
		if !chainTys[ty] {
			t.Errorf("link of type %s: %v", ty, s.inner)
		}
	}
	for _, k := range s.keys {
		if k == traceKeyTy {
			t.Errorf("a link at etcd's key %s: %v", k, s.keys)
		}
	}
	t.Logf("etcd interceptor: %s over %v keys %v; Value(TraceKey{}) = %v", s.ty, s.inner, s.keys, s.val)
}

// Use etcd's generated unary handler so the interceptor, when configured, runs.
type unaryProbe struct {
	pb.UnimplementedKVServer
	observe func(context.Context)
}

func (p *unaryProbe) Range(ctx context.Context, _ *pb.RangeRequest) (*pb.RangeResponse, error) {
	p.observe(ctx)
	return &pb.RangeResponse{}, nil
}

// checkUnaryChain checks grpcRunCtx's net/http keys (T-h6) and outgoing metadata
// (#102) on the live handler context. A failed FromOutgoingContext alone could
// mean a value of the wrong type, or a chain ending in an opaque wrapper.
func checkUnaryChain(t *testing.T, ctx context.Context) {
	t.Helper()
	tys, keys := chain(ctx), chainKeys(ctx)
	t.Logf("chain %v keys %v", tys, keys)
	if len(tys) == 0 || tys[len(tys)-1] != "context.backgroundCtx" {
		t.Errorf("chain does not end at Background(): %v", tys)
	}
	for _, ty := range tys {
		if !chainTys[ty] {
			t.Errorf("unexpected link of type %s", ty)
		}
	}
	for _, k := range keys {
		if netKeyTys[k] || k == "metadata.mdOutgoingKey" {
			t.Errorf("unexpected link at %s", k)
		}
	}
	in, ok := metadata.FromIncomingContext(ctx)
	if !ok || !slices.Equal(in.Get("x-probe"), []string{"client"}) {
		t.Errorf("missing incoming client marker: %v", in)
	}
	if out, ok := metadata.FromOutgoingContext(ctx); ok || out != nil {
		t.Errorf("unexpected outgoing metadata: %v, %v", out, ok)
	}

	// Obtain the actual private key from a positive control. grpc itself
	// installs a rawMD on this child. The parent must have no value at all.
	child := metadata.NewOutgoingContext(ctx, metadata.Pairs("x-probe", "server"))
	key, ok := field(reflect.ValueOf(child).Elem(), "key")
	if !ok || fmt.Sprintf("%T", key.Interface()) != "metadata.mdOutgoingKey" {
		t.Error("cannot identify grpc's outgoing key")
		return
	}
	if raw := child.Value(key.Interface()); fmt.Sprintf("%T", raw) != "metadata.rawMD" {
		t.Errorf("grpc installed %T, want metadata.rawMD", raw)
	}
	if out, ok := metadata.FromOutgoingContext(child); !ok || !slices.Equal(out.Get("x-probe"), []string{"server"}) {
		t.Errorf("missing outgoing control marker: %v", out)
	}
	if raw := ctx.Value(key.Interface()); raw != nil {
		t.Errorf("Value(mdOutgoingKey{}) = %T, want nil", raw)
	}
}

func TestRunCtxChainUnary(t *testing.T) {
	for _, viaHTTP := range []bool{false, true} {
		for _, prom := range []bool{false, true} {
			for _, otel := range []bool{false, true} {
				for _, dl := range []bool{false, true} {
					name := fmt.Sprintf("http=%v prom=%v otel=%v deadline=%v", viaHTTP, prom, otel, dl)
					t.Run(name, func(t *testing.T) {
						testRunCtxChainUnary(t, viaHTTP, prom, otel, dl)
					})
				}
			}
		}
	}
}

func testRunCtxChainUnary(t *testing.T, viaHTTP, prom, otel, dl bool) {
	var opts []grpc.ServerOption
	if prom {
		opts = append(opts, grpc.ChainUnaryInterceptor(grpcprom.NewServerMetrics().UnaryServerInterceptor()))
	}
	if otel {
		opts = append(opts, grpc.StatsHandler(otelgrpc.NewServerHandler(
			otelgrpc.WithTracerProvider(sdktrace.NewTracerProvider()))))
	}
	s := grpc.NewServer(opts...)
	ctxs := make(chan context.Context, 1)
	pb.RegisterKVServer(s, &unaryProbe{observe: func(ctx context.Context) {
		checkUnaryChain(t, ctx)
		ctxs <- ctx
	}})
	serve := serveTCP
	if viaHTTP {
		serve = serveHTTP
	}
	cc := serve(t, s)
	ctx := metadata.AppendToOutgoingContext(context.Background(), "x-probe", "client")
	if dl {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, time.Minute)
		defer cancel()
	}
	if _, err := pb.NewKVClient(cc).Range(ctx, &pb.RangeRequest{Key: []byte("k")}); err != nil {
		t.Fatal(err)
	}
	checkCauseAfter(t, t.Name(), <-ctxs)
}

// cancellableContext is etcd's require-leader wrapper (v3rpc/interceptor.go), its methods but Err
// promoted from the embedded WithCancel child.
type cancellableContext struct {
	context.Context
	mu           sync.RWMutex
	cancel       context.CancelFunc
	cancelReason error
}

func (c *cancellableContext) Cancel(reason error) {
	c.mu.Lock()
	c.cancelReason = reason
	c.mu.Unlock()
	c.cancel()
}

func (c *cancellableContext) Err() error {
	c.mu.RLock()
	defer c.mu.RUnlock()
	if c.cancelReason != nil {
		return c.cancelReason
	}
	return c.Context.Err()
}

// valueOnly answers Value as its parent; its Done, Err and Deadline panic.
type valueOnly struct{ p context.Context }

func (c valueOnly) Deadline() (time.Time, bool) { panic("Deadline") }
func (c valueOnly) Done() <-chan struct{}       { panic("Done") }
func (c valueOnly) Err() error                  { panic("Err") }
func (c valueOnly) Value(k any) any             { return c.p.Value(k) }

type otherKey struct{}

func TestIncomingOfValue(t *testing.T) {
	type res struct {
		md metadata.MD
		ok bool
	}
	from := func(ctx context.Context) res { md, ok := metadata.FromIncomingContext(ctx); return res{md, ok} }
	got := make(chan []res, 1)
	cc := startServer(t, []grpc.ServerOption{
		grpc.ChainStreamInterceptor(grpcprom.NewServerMetrics().StreamServerInterceptor()),
		grpc.StatsHandler(otelgrpc.NewServerHandler(otelgrpc.WithTracerProvider(sdktrace.NewTracerProvider()))),
	}, func(_ any, ss grpc.ServerStream) error {
		ci := ss.Context()
		inner, cancel := context.WithCancel(ci)
		w := &cancellableContext{Context: inner, cancel: cancel}
		w.Cancel(rpctypes.ErrGRPCNoLeader) // done, Err() is ErrGRPCNoLeader: FromIncomingContext does not care
		got <- []res{from(ci), from(inner), from(w), from(valueOnly{w}), from(context.WithValue(w, otherKey{}, 1))}
		return nil
	})
	runStream(t, cc, false)
	rs := <-got
	if !rs[0].ok || len(rs[0].md["token"]) == 0 {
		t.Fatalf("handler's metadata: %v", rs[0])
	}
	for i, r := range rs[1:] {
		if !reflect.DeepEqual(r, rs[0]) {
			t.Errorf("derived context %d: %v, handler's %v", i+1, r, rs[0])
		}
	}
	// Two unrelated contexts holding the same MD value at the key.
	md := metadata.MD{"token": {"y"}, "Mixed": {"a", "b"}}
	c1 := metadata.NewIncomingContext(context.Background(), md)
	c2 := metadata.NewIncomingContext(context.WithValue(context.TODO(), otherKey{}, 2), md)
	if r1, r2 := from(c1), from(c2); !reflect.DeepEqual(r1, r2) || !r1.ok {
		t.Errorf("same MD value: %v vs %v", r1, r2)
	}
	// Nothing at the key: (nil, false) for both.
	if r1, r2 := from(context.Background()), from(valueOnly{context.TODO()}); r1.ok || r2.ok || r1.md != nil || r2.md != nil {
		t.Errorf("no metadata: %v vs %v", r1, r2)
	}
}

type serverStreamWithCtx struct {
	grpc.ServerStream
	ctx *cancellableContext
}

// TestRawStreamKey: with and without grpc-prometheus's interceptor and otelgrpc's stats handler,
// through Serve and through ServeHTTP (the review's m1).
func TestRawStreamKey(t *testing.T) {
	type variant struct{ prom, otel, http bool }
	var vs []variant
	for _, prom := range []bool{false, true} {
		for _, otel := range []bool{false, true} {
			for _, h := range []bool{false, true} {
				vs = append(vs, variant{prom, otel, h})
			}
		}
	}
	for _, v := range vs {
		prom := v.prom
		got := make(chan string, 2)
		check := func(where string, ss grpc.ServerStream) {
			if reflect.TypeOf(ss).Kind() != reflect.Pointer {
				got <- fmt.Sprintf("%s: %T is not a pointer", where, ss)
				return
			}
			// T-g (Q1): the interface value's data word is the pointer itself (Go stores a
			// pointer-typed dynamic value directly in the interface's second word).
			if w := (*[2]unsafe.Pointer)(unsafe.Pointer(&ss))[1]; w != reflect.ValueOf(ss).UnsafePointer() {
				got <- fmt.Sprintf("%s: %T's data word %p is not its pointer", where, ss, w)
				return
			}
			m := map[grpc.ServerStream]int{ss: 1}
			k := map[grpc.ServerStream]int{serverStreamWithCtx{ServerStream: ss, ctx: &cancellableContext{}}: 1}
			if m[ss] != 1 || len(k) != 1 {
				got <- where + ": map"
				return
			}
			got <- fmt.Sprintf("%s ok: %T", where, ss)
		}
		var ics []grpc.StreamServerInterceptor
		if prom {
			ics = append(ics, grpcprom.NewServerMetrics().StreamServerInterceptor())
		}
		// etcd's newStreamInterceptor's position: the last interceptor of the chain.
		ics = append(ics, func(srv any, ss grpc.ServerStream, info *grpc.StreamServerInfo, h grpc.StreamHandler) error {
			check("interceptor", ss)
			return h(srv, ss)
		})
		opts := []grpc.ServerOption{grpc.ChainStreamInterceptor(ics...)}
		if v.otel {
			opts = append(opts, grpc.StatsHandler(otelgrpc.NewServerHandler(
				otelgrpc.WithTracerProvider(sdktrace.NewTracerProvider()))))
		}
		start := startServer
		if v.http {
			start = startServerHTTP
		}
		cc := start(t, opts, func(_ any, ss grpc.ServerStream) error { check("handler", ss); return nil })
		runStream(t, cc, false)
		for i := 0; i < 2; i++ {
			s := <-got
			t.Logf("%+v: %s", v, s)
			if !strings.Contains(s, " ok: ") {
				t.Errorf("%+v: %s", v, s)
			}
		}
	}
}

// strictCtx: a WithCancel child whose Err() panics unless Done is closed, and returns
// ErrGRPCNoLeader once it is (as etcd's wrapper after its monitor's Cancel). It counts Err calls.
type strictCtx struct {
	context.Context
	errs atomic.Int32
}

func (c *strictCtx) Err() error {
	c.errs.Add(1)
	select {
	case <-c.Context.Done():
		return rpctypes.ErrGRPCNoLeader
	default:
		panic("Err() before Done")
	}
}

func TestRenewHTTPErrTiming(t *testing.T) {
	block := make(chan struct{})
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path == "/block" {
			select {
			case <-block:
			case <-r.Context().Done():
			}
			return
		}
		b, _ := proto.Marshal(&pb.LeaseKeepAliveResponse{ID: 7, TTL: 5})
		w.Header().Set("Content-Type", "application/protobuf")
		w.Write(b)
	}))
	defer srv.Close()
	defer close(block)
	rt := &http.Transport{}

	inner, cancel := context.WithCancel(context.Background())
	c := &strictCtx{Context: inner}
	ttl, err := leasehttp.RenewHTTP(c, lease.LeaseID(7), srv.URL+"/renew", rt)
	if err != nil || ttl != 5 {
		t.Fatalf("renew: %v %v", ttl, err)
	}
	t.Logf("success: Err() called %d times", c.errs.Load())

	done := make(chan error, 1)
	go func() {
		_, err := leasehttp.RenewHTTP(c, lease.LeaseID(7), srv.URL+"/block", rt)
		done <- err
	}()
	time.Sleep(200 * time.Millisecond)
	cancel()
	err = <-done
	if err == nil {
		t.Fatal("no error after cancel")
	}
	t.Logf("cancelled: %v (%T); Is(Canceled)=%v Is(ErrGRPCNoLeader)=%v; Err() called %d times",
		err, err, errors.Is(err, context.Canceled), errors.Is(err, rpctypes.ErrGRPCNoLeader), c.errs.Load())

	// Already cancelled when RenewHTTP is called (the M1 finding of the T-g review): the
	// transport's WithCancelCause(req.Context()) calls the caller's Err() synchronously, on the
	// caller's goroutine, in propagateCancel's already-done arm and in Cause (go1.27.3
	// context.go:487, 290). Err() is called, and the error returned is a non-nil *url.Error whose
	// Error() and errors.Is answer, as the spec's post (applyErrIs of every client error) has it.
	pre, cancelPre := context.WithCancel(context.Background())
	cancelPre()
	cp := &strictCtx{Context: pre}
	_, err = leasehttp.RenewHTTP(cp, lease.LeaseID(7), srv.URL+"/renew", rt)
	if err == nil {
		t.Fatal("pre-cancelled: no error")
	}
	var ue *url.Error
	if !errors.As(err, &ue) {
		t.Fatalf("pre-cancelled: %v (%T) is not a *url.Error", err, err)
	}
	if cp.errs.Load() == 0 {
		t.Fatal("pre-cancelled: Err() not called (the M1 claim no longer holds: update the notes)")
	}
	_ = err.Error()
	t.Logf("pre-cancelled: %v (%T); Is(ErrLeaseNotFound)=%v; Err() called %d times",
		err, err, errors.Is(err, lease.ErrLeaseNotFound), cp.errs.Load())
}

// spanOnlyCtx answers Value and panics on every other method (T-g, Q2).
type spanOnlyCtx struct{ v any }

func (spanOnlyCtx) Deadline() (time.Time, bool) { panic("Deadline called") }
func (spanOnlyCtx) Done() <-chan struct{}       { panic("Done called") }
func (spanOnlyCtx) Err() error                  { panic("Err called") }
func (c spanOnlyCtx) Value(key any) any         { return c.v }

// TestSpanFromContextValueOnly: otel's SpanFromContext reads only ctx.Value(currentSpanKey): a
// context whose Done, Err and Deadline panic works, answering nil (the no-op span) or a span.
func TestSpanFromContextValueOnly(t *testing.T) {
	sp := oteltrace.SpanFromContext(spanOnlyCtx{})
	if sp == nil || sp.SpanContext().IsValid() {
		t.Fatalf("nil value: got %v", sp)
	}
	sc := oteltrace.NewSpanContext(oteltrace.SpanContextConfig{TraceID: [16]byte{1}, SpanID: [8]byte{1}})
	want := oteltrace.SpanFromContext(oteltrace.ContextWithSpanContext(context.Background(), sc))
	got := oteltrace.SpanFromContext(spanOnlyCtx{v: want})
	if !got.SpanContext().Equal(want.SpanContext()) || !got.SpanContext().IsValid() {
		t.Fatalf("span value: got %v, want %v", got, want)
	}
}

// panicTraceCtx (T-h0): a context whose every method delegates to a real WithCancel child, except
// Value at net/http's httptrace key, which panics. It meets isContext's and srvCtxWeak's clauses
// (their Value clause speaks only of &cancelCtxKey).
type panicTraceCtx struct{ context.Context }

func (c panicTraceCtx) Value(k any) any {
	if fmt.Sprintf("%T", k) == "httptrace.clientEventContextKey" {
		panic("Value(httptrace key)")
	}
	return c.Context.Value(k)
}

// TestRenewHTTPValuePanics (T-h0, the refutation of RenewHTTP.spec as landed): RenewHTTP panics on
// such a context (net/http's Transport.roundTrip calls httptrace.ContextClientTrace(ctx)).
func TestRenewHTTPValuePanics(t *testing.T) {
	hs := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {}))
	defer hs.Close()
	inner, cancel := context.WithCancel(context.Background())
	defer cancel()
	defer func() {
		r := recover()
		if r == nil {
			t.Fatal("RenewHTTP did not panic (T-h0 no longer holds: update the notes)")
		}
		t.Logf("recovered: %v", r)
	}()
	leasehttp.RenewHTTP(panicTraceCtx{inner}, lease.LeaseID(1), hs.URL+"/leases", &http.Transport{})
}

type thKey struct{}

func newWrapper() *cancellableContext {
	inner, cancel := context.WithCancel(context.Background())
	return &cancellableContext{Context: inner, cancel: cancel}
}

// TestWithTimeoutWeak (T-h3): context.WithTimeout over etcd's wrapper (directly, and under a
// WithValue, Tracer.Start's link). Already cancelled with ErrGRPCNoLeader: the child is done, its
// Err() is ErrGRPCNoLeader (propagateCancel's already-done arm), not Canceled or DeadlineExceeded,
// and cancel() keeps it. Not yet done: the child registers with the wrapper's inner *cancelCtx, so
// the wrapper's Cancel(ErrGRPCNoLeader) gives it Canceled; its own timeout DeadlineExceeded, its
// cancel() Canceled.
func TestWithTimeoutWeak(t *testing.T) {
	for _, val := range []bool{false, true} {
		wrap := func(w *cancellableContext) context.Context {
			if val {
				return context.WithValue(w, thKey{}, 1)
			}
			return w
		}
		w := newWrapper()
		w.Cancel(rpctypes.ErrGRPCNoLeader)
		c, cancel := context.WithTimeout(wrap(w), time.Minute)
		<-c.Done()
		if c.Err() != rpctypes.ErrGRPCNoLeader || errors.Is(c.Err(), context.Canceled) ||
			errors.Is(c.Err(), context.DeadlineExceeded) {
			t.Fatalf("val=%v already done: %v", val, c.Err())
		}
		cancel()
		if c.Err() != rpctypes.ErrGRPCNoLeader {
			t.Fatalf("val=%v: cancel() changed Err to %v", val, c.Err())
		}
		w = newWrapper()
		c, cancel = context.WithTimeout(wrap(w), time.Minute)
		if c.Err() != nil {
			t.Fatalf("val=%v: Err before done: %v", val, c.Err())
		}
		// T-j: parentCancelCtx found the wrapper's embedded *cancelCtx (ctxDoneErr's #HParentCC):
		// the child is registered in its children map (no afterFuncer arm, no goroutine), and the
		// child's Value(&cancelCtxKey) is its own embedded *cancelCtx (madeCancelCtx), seen through
		// context.Cause, which reads that cancelCtx's cause.
		if n := registered(w); n != 1 {
			t.Fatalf("val=%v: %d children registered with the wrapper's *cancelCtx, want 1", val, n)
		}
		if ty := fmt.Sprintf("%T", c); ty != "*context.timerCtx" {
			t.Fatalf("val=%v: child is a %s", val, ty)
		}
		w.Cancel(rpctypes.ErrGRPCNoLeader)
		<-c.Done()
		if c.Err() != context.Canceled {
			t.Fatalf("val=%v registered: %v", val, c.Err())
		}
		cancel()
		w = newWrapper()
		c, cancel = context.WithTimeout(wrap(w), time.Millisecond)
		<-c.Done()
		if c.Err() != context.DeadlineExceeded {
			t.Fatalf("val=%v timeout: %v", val, c.Err())
		}
		cancel()
		w = newWrapper()
		c, cancel = context.WithTimeout(wrap(w), time.Minute)
		cancel()
		if c.Err() != context.Canceled {
			t.Fatalf("val=%v cancel: %v", val, c.Err())
		}
	}
}

// TestNoLeaderTyped (T-h2): ErrGRPCNoLeader is a *status.Error, an error.
func TestNoLeaderTyped(t *testing.T) {
	var a any = rpctypes.ErrGRPCNoLeader
	e, ok := a.(error)
	if !ok || e == nil {
		t.Fatal("ErrGRPCNoLeader is not an error")
	}
	if got := fmt.Sprintf("%T", e); got != "*status.Error" {
		t.Fatalf("dynamic type %s", got)
	}
}

// nilCancelCtx (T-h5): a context whose every method delegates to a real WithCancel child, except
// Value at context's own &cancelCtxKey, where it returns a nil pointer of the dynamic type the
// child returns (*context.cancelCtx, built by reflect: the type is unexported). Value(&cancelCtxKey)
// returns, with no fact of the value: what T-h2's ctxDoneErr "#HValueAny" admits.
type nilCancelCtx struct{ context.Context }

func (c nilCancelCtx) Value(k any) any {
	v := c.Context.Value(k)
	if fmt.Sprintf("%T", v) == "*context.cancelCtx" {
		return reflect.Zero(reflect.TypeOf(v)).Interface()
	}
	return v
}

// TestRenewHTTPNilCancelCtxPanics (T-h5): RenewHTTP panics on such a context: net/http's
// WithCancelCause(req.Context()) calls propagateCancel, whose parentCancelCtx asserts the value to
// *cancelCtx (ok) and loads its done field through the nil pointer (go1.27.3 context.go:403-411).
func TestRenewHTTPNilCancelCtxPanics(t *testing.T) {
	hs := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {}))
	defer hs.Close()
	inner, cancel := context.WithCancel(context.Background())
	defer cancel()
	defer func() {
		r := recover()
		if r == nil {
			t.Fatal("RenewHTTP did not panic (T-h5 no longer holds: update the notes)")
		}
		t.Logf("recovered: %v", r)
	}()
	leasehttp.RenewHTTP(nilCancelCtx{inner}, lease.LeaseID(1), hs.URL+"/leases", &http.Transport{})
}

// afterFuncCtx (T-j, a finding while writing it): a context whose every method delegates to a real
// WithCancel child, except Value at context's own &cancelCtxKey, where it returns nil (no
// *cancelCtx: what ctxDoneErr's #HValue admits), and an AfterFunc method, which panics. Without a
// parent-cancel clause (T-h2's ctxDoneErr dropped #HParentCC), it meets ctxDoneErr.
type afterFuncCtx struct{ context.Context }

func (c afterFuncCtx) Value(k any) any {
	v := c.Context.Value(k)
	if fmt.Sprintf("%T", v) == "*context.cancelCtx" {
		return nil
	}
	return v
}

func (c afterFuncCtx) AfterFunc(f func()) func() bool { panic("AfterFunc called") }

// TestRenewHTTPAfterFuncPanics (T-j): RenewHTTP panics on such a context: net/http's
// WithCancelCause(req.Context()) calls propagateCancel; parentCancelCtx fails (Value gives no
// *cancelCtx), so propagateCancel takes its afterFuncer arm and calls the context's AfterFunc
// (go1.27.3 context.go:497-510). So ctxDoneErr keeps a parent-cancel clause (#HParentCC, with
// madeCancelCtx in place of isCancelCtx).
func TestRenewHTTPAfterFuncPanics(t *testing.T) {
	hs := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {}))
	defer hs.Close()
	inner, cancel := context.WithCancel(context.Background())
	defer cancel()
	defer func() {
		r := recover()
		if r == nil {
			t.Fatal("RenewHTTP did not panic (the T-j finding no longer holds: update the notes)")
		}
		t.Logf("recovered: %v", r)
	}()
	leasehttp.RenewHTTP(afterFuncCtx{inner}, lease.LeaseID(1), hs.URL+"/leases", &http.Transport{})
}

// registered counts the children registered with the wrapper's embedded *context.cancelCtx.
func registered(w *cancellableContext) int {
	m, ok := field(reflect.ValueOf(w.Context).Elem(), "children")
	if !ok {
		panic("no children field")
	}
	return m.Len()
}

// TestRenewHTTPWeakChild (T-j): RenewHTTP over the child context.WithTimeout makes of etcd's wrapper
// (directly, and under a WithValue): what v3rpc.wp_WithTimeout_srv gives (ctxChildErr, so ctxDoneErr)
// and RenewHTTP.spec takes. Live, it returns the TTL; with the wrapper already cancelled with
// ErrGRPCNoLeader (the child's *cancelCtx stores ErrGRPCNoLeader, not a context error), and with the
// wrapper cancelled after the child was made (registered), it returns an error; it never panics.
func TestRenewHTTPWeakChild(t *testing.T) {
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, _ := proto.Marshal(&pb.LeaseKeepAliveResponse{ID: 7, TTL: 5})
		w.Header().Set("Content-Type", "application/protobuf")
		w.Write(b)
	}))
	defer srv.Close()
	rt := &http.Transport{}
	for _, val := range []bool{false, true} {
		wrap := func(w *cancellableContext) context.Context {
			if val {
				return context.WithValue(w, thKey{}, 1)
			}
			return w
		}
		w := newWrapper()
		c, cancel := context.WithTimeout(wrap(w), time.Minute)
		ttl, err := leasehttp.RenewHTTP(c, lease.LeaseID(7), srv.URL+"/renew", rt)
		if err != nil || ttl != 5 {
			t.Fatalf("val=%v live: %v %v", val, ttl, err)
		}
		w.Cancel(rpctypes.ErrGRPCNoLeader)
		<-c.Done()
		if _, err := leasehttp.RenewHTTP(c, lease.LeaseID(7), srv.URL+"/renew", rt); err == nil {
			t.Fatalf("val=%v cancelled after: no error", val)
		}
		cancel()
		w = newWrapper()
		w.Cancel(rpctypes.ErrGRPCNoLeader)
		c, cancel = context.WithTimeout(wrap(w), time.Minute)
		if c.Err() != rpctypes.ErrGRPCNoLeader {
			t.Fatalf("val=%v: child Err %v", val, c.Err())
		}
		_, err = leasehttp.RenewHTTP(c, lease.LeaseID(7), srv.URL+"/renew", rt)
		if err == nil {
			t.Fatalf("val=%v already done: no error", val)
		}
		t.Logf("val=%v already done: %v (%T)", val, err, err)
		cancel()
	}
}

// causeBadErr (Addendum T-k; the T-j review's MAJ-1): an error whose Is panics, used as a context's
// cause.
type causeBadErr struct{}

func (causeBadErr) Error() string { return "bad cause" }
func (causeBadErr) Is(error) bool { panic("causeBadErr.Is called") }

// TestRenewHTTPCausePanics (Addendum T-k, notes/renewhttp-cause-refuted.md; the review's test): a
// context made by context.WithDeadlineCause(Background(), d, causeBadErr{}) (Perennial's spec gives
// isContext, so ctxDoneErr, and netCtxOk holds) makes RenewHTTP return a *url.Error wrapping the
// cause (net/http returns context.Cause of the request's context once done, go1.27.3
// net/http/transport.go:698), on which LeaseRenew's errors.Is(err, lease.ErrLeaseNotFound) panics:
// already past the deadline, and with the deadline firing mid-call (the transport's child registered
// with the context's *cancelCtx, whose cancel passes its cause).
func TestRenewHTTPCausePanics(t *testing.T) {
	for _, live := range []bool{false, true} {
		hs := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			if live {
				select {
				case <-r.Context().Done():
				case <-time.After(3 * time.Second):
				}
			}
		}))
		d := time.Now().Add(-time.Second)
		if live {
			d = time.Now().Add(200 * time.Millisecond)
		}
		ctx, cancel := context.WithDeadlineCause(context.Background(), d, causeBadErr{})
		_, err := leasehttp.RenewHTTP(ctx, lease.LeaseID(1), hs.URL+"/leases", &http.Transport{})
		cancel()
		hs.Close()
		var ue *url.Error
		if !errors.As(err, &ue) {
			t.Fatalf("live=%v: %v (%T) is not a *url.Error", live, err, err)
		}
		if _, ok := ue.Err.(causeBadErr); !ok {
			t.Fatalf("live=%v: unwrap %T, want the cause", live, ue.Err)
		}
		r := func() (r any) {
			defer func() { r = recover() }()
			errors.Is(err, lease.ErrLeaseNotFound) // as EtcdServer.LeaseRenew does
			return nil
		}()
		if r == nil {
			t.Fatalf("live=%v: errors.Is did not panic (T-k no longer holds: update the notes)", live)
		}
		t.Logf("live=%v: err=%v; recovered: %v", live, err, r)
	}
}

// checkCauseAfter: once the call has ended, the handler's context is done and context.Cause of it
// is a context error, as is what every link of it stores (Addendum T-k, grpcRunCtx's
// v3rpc.ctxStdCause).
func checkCauseAfter(t *testing.T, name string, ctx context.Context) {
	t.Helper()
	select {
	case <-ctx.Done():
	case <-time.After(10 * time.Second):
		t.Fatalf("%s: the handler's context is not done after the call", name)
	}
	if c := context.Cause(ctx); c != context.Canceled && c != context.DeadlineExceeded {
		t.Errorf("%s: Cause of the run context is %T %v", name, c, c)
	}
	checkStored(t, name, ctx, true)
}

// stdErr: err is one of context's two errors (v3rpc.ctxErrs).
func stdErr(err any) bool { return err == context.Canceled || err == context.DeadlineExceeded }

// checkStored walks every link of ctx, down to Background(), and checks what each *cancelCtx (a
// link itself, or a *timerCtx's embedded one) stores: err and cause are nil, or both are one of
// context's two errors (v3rpc.ctxStdCause: isContextX at v3rpc.ctxErrs). done: at least one link is
// cancelled. It returns the number of *cancelCtxs seen.
func checkStored(t *testing.T, name string, ctx context.Context, done bool) int {
	t.Helper()
	n, cancelled := 0, 0
	for link := 0; ; link++ {
		v := reflect.ValueOf(ctx)
		var cc reflect.Value
		switch ty := fmt.Sprintf("%T", ctx); ty {
		case "*context.valueCtx":
			p, _ := field(v.Elem(), "Context")
			ctx = p.Interface().(context.Context)
			continue
		case "*context.cancelCtx":
			cc = v.Elem()
		case "*context.timerCtx":
			cc, _ = field(v.Elem(), "cancelCtx")
		case "context.backgroundCtx":
			if n == 0 {
				t.Errorf("%s: no *cancelCtx in the chain", name)
			}
			if done && cancelled == 0 {
				t.Errorf("%s: no *cancelCtx of the chain is cancelled", name)
			}
			return n
		default:
			t.Fatalf("%s: link %d of type %s", name, link, ty)
		}
		n++
		mu := cc.FieldByName("mu").Addr().UnsafePointer()
		(*sync.Mutex)(mu).Lock()
		ef, _ := field(cc, "err")
		err := ef.Addr().Interface().(*atomic.Value).Load()
		cf, _ := field(cc, "cause")
		cause := cf.Interface()
		(*sync.Mutex)(mu).Unlock()
		switch {
		case err == nil && cause == nil:
		case stdErr(err) && stdErr(cause):
			cancelled++
		default:
			t.Errorf("%s: link %d stores err %T %v, cause %T %v", name, link, err, err, cause, cause)
		}
		p, _ := field(cc, "Context")
		ctx = p.Interface().(context.Context)
	}
}

// TestRunCtxEnds (T-k, 2026-12-28): what every link of grpc's run context stores while a stream's
// handler runs, and once the call ends in each way it can: the client cancels it, its deadline
// passes, the client closes its connection, the server stops (Stop), or the server drains
// (GracefulStop, the handler returning). Over HTTP/2 served by grpc and through ServeHTTP (there
// GracefulStop is left out: grpc's handler transport does not implement Drain).
func TestRunCtxEnds(t *testing.T) {
	for _, viaHTTP := range []bool{false, true} {
		for _, end := range []string{"return", "client cancel", "deadline", "client close", "Stop", "GracefulStop"} {
			if viaHTTP && end == "GracefulStop" {
				continue
			}
			name := fmt.Sprintf("http=%v end=%s", viaHTTP, end)
			t.Run(name, func(t *testing.T) {
				ctxs := make(chan context.Context, 1)
				release := make(chan struct{})
				s := grpc.NewServer()
				s.RegisterService(&grpc.ServiceDesc{
					ServiceName: "t.S",
					HandlerType: (*any)(nil),
					Streams: []grpc.StreamDesc{{StreamName: "S", ServerStreams: true, ClientStreams: true,
						Handler: func(_ any, ss grpc.ServerStream) error {
							ctxs <- ss.Context()
							select {
							case <-release:
							case <-ss.Context().Done():
							}
							return nil
						}}},
				}, struct{}{})
				serve := serveTCP
				if viaHTTP {
					serve = serveHTTP
				}
				cc := serve(t, s)
				ctx, cancel := context.WithCancel(context.Background())
				defer cancel()
				want := context.Canceled
				if end == "deadline" {
					ctx, cancel = context.WithTimeout(ctx, 500*time.Millisecond)
					defer cancel()
					want = nil // Canceled or DeadlineExceeded: the client's reset races the server's timer
				}
				if _, err := cc.NewStream(ctx, &streamDesc, "/t.S/S"); err != nil {
					t.Fatal(err)
				}
				run := <-ctxs
				if run.Err() == nil {
					checkStored(t, name+" (running)", run, false)
				}
				switch end {
				case "return":
					close(release)
				case "client cancel":
					cancel()
				case "client close":
					cc.Close()
				case "Stop":
					s.Stop()
				case "GracefulStop":
					stopped := make(chan struct{})
					go func() { s.GracefulStop(); close(stopped) }()
					time.Sleep(50 * time.Millisecond)
					checkStored(t, name+" (draining)", run, false)
					close(release)
					<-stopped
				}
				checkCauseAfter(t, name, run)
				if c := context.Cause(run); want != nil && c != want {
					t.Errorf("Cause is %v, want %v", c, want)
				}
				t.Logf("%d *cancelCtx links, Err %v, Cause %v", checkStored(t, name, run, true), run.Err(), context.Cause(run))
			})
		}
	}
}

// TestRunCtxServerDeadline: a deadline only the server acts on (the client sends grpc-timeout but
// never resets the stream). Over grpc's HTTP/2 two timers of the server race, the context's own
// (DeadlineExceeded) and the transport's, which closes the stream and cancels the context (Canceled;
// grpc v1.84.0 internal/transport/http2_server.go:607), so either error is right there.
func TestRunCtxServerDeadline(t *testing.T) {
	for _, viaHTTP := range []bool{false, true} {
		ctxs := make(chan context.Context, 1)
		start := startServer
		if viaHTTP {
			start = startServerHTTP
		}
		cc := start(t, nil, func(_ any, ss grpc.ServerStream) error {
			ctxs <- ss.Context()
			<-ss.Context().Done()
			return nil
		})
		// a client context whose Deadline() is near but which is itself never done
		ctx := deadlineOnly{context.Background(), time.Now().Add(300 * time.Millisecond)}
		if _, err := cc.NewStream(ctx, &streamDesc, "/t.S/S"); err != nil {
			t.Fatal(err)
		}
		run := <-ctxs
		name := fmt.Sprintf("http=%v server deadline", viaHTTP)
		checkCauseAfter(t, name, run)
		if c := context.Cause(run); c != run.Err() || viaHTTP && c != context.DeadlineExceeded {
			t.Errorf("%s: Err %v, Cause %v", name, run.Err(), c)
		}
		t.Logf("%s: Err %v, Cause %v", name, run.Err(), context.Cause(run))
	}
}

// deadlineOnly reports a deadline and is never done.
type deadlineOnly struct {
	context.Context
	d time.Time
}

func (c deadlineOnly) Deadline() (time.Time, bool) { return c.d, true }

// causeOk: nil, a context error or ErrGRPCNoLeader (v3rpc.ctxCauseOk's set).
func causeOk(c error) bool {
	return c == nil || c == context.Canceled || c == context.DeadlineExceeded || c == rpctypes.ErrGRPCNoLeader
}

func newWrapperOf(parent context.Context) *cancellableContext {
	inner, cancel := context.WithCancel(parent)
	return &cancellableContext{Context: inner, cancel: cancel}
}

// TestCauseCancellable (Addendum T-k): context.Cause of etcd's require-leader wrapper and of the
// children context makes over it (WithTimeout, as LeaseRenew; WithCancelCause, as net/http's
// transport; through a WithValue, as Tracer.Start) is nil, a context error or ErrGRPCNoLeader:
// before any cancel; in the window between Cancel's reason and its cancel() (Cause returns the
// reason, ErrGRPCNoLeader); after Cancel(ErrGRPCNoLeader) (Canceled, the inner cancelCtx's cause);
// after the run context's cancel; and on a child's own timeout.
func TestCauseCancellable(t *testing.T) {
	type kv struct{}
	check := func(what string, ctx context.Context, want error) {
		t.Helper()
		c := context.Cause(ctx)
		if !causeOk(c) {
			t.Errorf("%s: Cause %T %v outside the set", what, c, c)
		}
		if c != want {
			t.Errorf("%s: Cause %v, want %v", what, c, want)
		}
	}
	// the window: the reason stored, cancel() not yet called
	{
		w := newWrapperOf(context.Background())
		check("live wrapper", w, nil)
		w.mu.Lock()
		w.cancelReason = rpctypes.ErrGRPCNoLeader
		w.mu.Unlock()
		check("wrapper in Cancel's window", w, rpctypes.ErrGRPCNoLeader)
		c1, cancel1 := context.WithTimeout(w, time.Hour)
		defer cancel1()
		check("WithTimeout child made in the window (registered, live)", c1, nil)
		w.cancel()
		check("wrapper after the window", w, context.Canceled)
		<-c1.Done()
		check("child after the window", c1, context.Canceled)
	}
	// Cancel(ErrGRPCNoLeader), children made before and after
	{
		parent, pcancel := context.WithCancel(context.Background())
		defer pcancel()
		w := newWrapperOf(parent)
		before, cb := context.WithTimeout(context.WithValue(w, kv{}, 1), time.Hour)
		defer cb()
		beforeC, cbc := context.WithCancelCause(w)
		defer cbc(nil)
		w.Cancel(rpctypes.ErrGRPCNoLeader)
		check("wrapper after Cancel(ErrGRPCNoLeader)", w, context.Canceled)
		<-before.Done()
		check("WithTimeout child made before", before, context.Canceled)
		<-beforeC.Done()
		check("WithCancelCause child made before", beforeC, context.Canceled)
		after, ca := context.WithTimeout(context.WithValue(w, kv{}, 1), time.Hour)
		defer ca()
		check("WithTimeout child made after", after, context.Canceled)
		if after.Err() != rpctypes.ErrGRPCNoLeader {
			t.Errorf("child made after: Err %v, want ErrGRPCNoLeader", after.Err())
		}
		afterC, cac := context.WithCancelCause(w)
		defer cac(nil)
		check("WithCancelCause child made after", afterC, context.Canceled)
	}
	// the run context cancelled
	{
		parent, pcancel := context.WithTimeout(context.Background(), time.Hour)
		w := newWrapperOf(parent)
		ch, cc := context.WithTimeout(w, time.Hour)
		defer cc()
		pcancel()
		<-w.Done()
		<-ch.Done()
		check("wrapper after the run context's cancel", w, context.Canceled)
		check("its child", ch, context.Canceled)
		p2, p2cancel := context.WithTimeout(context.Background(), time.Millisecond)
		defer p2cancel()
		w2 := newWrapperOf(p2)
		<-w2.Done()
		check("wrapper after the run context's deadline", w2, context.DeadlineExceeded)
	}
	// the child's own timeout and cancel
	{
		w := newWrapperOf(context.Background())
		ch, cc := context.WithTimeout(w, time.Millisecond)
		defer cc()
		<-ch.Done()
		check("child's own timeout", ch, context.DeadlineExceeded)
		check("wrapper meanwhile", w, nil)
		ch2, cc2 := context.WithTimeout(w, time.Hour)
		cc2()
		check("child's own cancel", ch2, context.Canceled)
	}
}

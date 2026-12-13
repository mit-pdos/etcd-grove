// Package promutf8 checks grpc-prometheus's server interceptors on a method name that is not valid
// UTF-8 (notes/axiom-review/prom-utf8-fullmethod.md; ledger 2026-12-10 "grpc-prometheus
// UnaryServerInterceptor: FullMethod valid UTF-8"), at the versions etcd's server builds
// (providers/prometheus v1.1.0, go-grpc-middleware/v2 v2.3.4, client_golang v1.24.1, grpc v1.84.0)
// and in etcd's configuration (NewServerMetrics(), no interceptor options). The reporter splits
// info.FullMethod into the service and method label values and calls CounterVec.WithLabelValues,
// which panics on a label value that is not valid UTF-8 (counter.go:283-288, labels.go:166-184),
// before the handler is called. With a valid name the unary interceptor is transparent: the
// handler is called once, with the same context, and its result is returned unchanged.
package promutf8

import (
	"context"
	"errors"
	"fmt"
	"testing"

	grpc_prometheus "github.com/grpc-ecosystem/go-grpc-middleware/providers/prometheus"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

type key struct{}

// The transparent path, at etcd's configuration and one of etcd's generated method names.
func TestTransparent(t *testing.T) {
	m := grpc_prometheus.NewServerMetrics()
	ic := m.UnaryServerInterceptor()
	ctx := context.WithValue(context.Background(), key{}, 1)
	info := &grpc.UnaryServerInfo{FullMethod: "/etcdserverpb.KV/Put"}
	errs := []error{nil, status.Error(codes.Unavailable, "x"), fmt.Errorf("w: %w", context.Canceled),
		context.DeadlineExceeded, errors.New("plain")}
	for _, e := range errs {
		calls := 0
		var seen context.Context
		h := func(c context.Context, r any) (any, error) { calls++; seen = c; return r, e }
		resp, err := ic(ctx, "req", info, h)
		if calls != 1 || seen != ctx || resp != "req" || err != e {
			t.Fatalf("not transparent: calls=%d sameCtx=%v resp=%v err=%v want %v", calls, seen == ctx, resp, err, e)
		}
	}
	resp, err := ic(ctx, nil, info, func(c context.Context, r any) (any, error) { return nil, nil })
	if resp != nil || err != nil {
		t.Fatal("nil response not passed through")
	}
}

// A valid UTF-8 name that is not ASCII: no panic (the premise is UTF-8 validity, not ASCII).
func TestValidNonASCIIFullMethod(t *testing.T) {
	m := grpc_prometheus.NewServerMetrics()
	ic := m.UnaryServerInterceptor()
	info := &grpc.UnaryServerInfo{FullMethod: "/svcé/méthode"}
	called := false
	if _, err := ic(context.Background(), "req", info, func(c context.Context, r any) (any, error) { called = true; return nil, nil }); err != nil || !called {
		t.Fatalf("err=%v called=%v", err, called)
	}
}

// FullMethod not valid UTF-8 (a stray continuation byte, an overlong form, a surrogate): the unary
// interceptor panics in ServerReporter (WithLabelValues) before the handler. The axiom without the
// premise claimed no panic here.
func TestInvalidUTF8FullMethod(t *testing.T) {
	for _, fm := range []string{"/svc/\xff", "/\xc0\x80/m", "/s/\xed\xa0\x80"} {
		m := grpc_prometheus.NewServerMetrics()
		ic := m.UnaryServerInterceptor()
		info := &grpc.UnaryServerInfo{FullMethod: fm}
		called := false
		r := func() (r any) {
			defer func() { r = recover() }()
			ic(context.Background(), "req", info, func(c context.Context, r any) (any, error) { called = true; return nil, nil })
			return nil
		}()
		if r == nil {
			t.Fatalf("%q: no panic", fm)
		}
		if called {
			t.Fatalf("%q: handler called before the panic", fm)
		}
		t.Logf("%q: panics before the handler: %v", fm, r)
	}
}

type fakeStream struct {
	grpc.ServerStream
	ctx context.Context
}

func (s fakeStream) Context() context.Context { return s.ctx }

// A name with no '/' is reported as service and method "unknown" (splitFullMethodName), so invalid
// bytes there do not panic: valid UTF-8 is sufficient, not necessary.
func TestInvalidUTF8NoSlash(t *testing.T) {
	m := grpc_prometheus.NewServerMetrics()
	ic := m.UnaryServerInterceptor()
	info := &grpc.UnaryServerInfo{FullMethod: "\xed\xa0\x80"}
	if _, err := ic(context.Background(), "req", info, func(c context.Context, r any) (any, error) { return nil, nil }); err != nil {
		t.Fatal(err)
	}
}

// The stream interceptor has the same reporter: on a non-UTF-8 FullMethod it panics before the
// handler too (grpc_prometheus.ServerMetrics.StreamServerInterceptor.wp_proof, srvStreamInfoIs:
// recorded in the review, not fixed here).
func TestInvalidUTF8StreamFullMethod(t *testing.T) {
	m := grpc_prometheus.NewServerMetrics()
	ic := m.StreamServerInterceptor()
	info := &grpc.StreamServerInfo{FullMethod: "/svc/\xff", IsServerStream: true}
	called := false
	r := func() (r any) {
		defer func() { r = recover() }()
		ic(nil, fakeStream{ctx: context.Background()}, info, func(srv any, ss grpc.ServerStream) error { called = true; return nil })
		return nil
	}()
	if r == nil || called {
		t.Fatalf("panic=%v called=%v", r, called)
	}
	t.Logf("stream: panics before the handler: %v", r)
}
